import Lean
import Lean.Util.CollectAxioms

/-! Standalone read-only diagnostic. The theorems do not import this module.
The input is the list of local modules and one or more theorems of interest.
For each declaration reached, follow constants from its type and body. Compare
the resulting set to Lean's own axiom collector, which walks terms separately. -/
open Lean

private def inspect (env : Environment) (src : NameMap Name) (root : Name) : IO Unit := do
  let some (.thmInfo _) := env.find? root | throw <| IO.userError s!"no theorem {root}"
  let mut stack := #[root]
  let mut reached : NameSet := {root}
  let mut mods : NameSet := {}
  let mut axs : NameSet := {}
  let mut nLocal := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    let some c := env.find? n | throw <| IO.userError s!"unresolved {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe or partial {n}"
    if c.isAxiom then
      unless #["propext","Classical.choice","Quot.sound"].contains n.toString do
        throw <| IO.userError s!"unexpected axiom {n}"
      axs := axs.insert n
    let deps := c.getUsedConstantsAsSet
    if let some m := src.find? n then
      nLocal := nLocal+1
      mods := mods.insert m
      let inside := deps.toArray.filter (fun r => src.contains r)
      IO.println s!"visit\t{root}\t{m}\t{n}\t{String.intercalate " " (inside.toList.map Name.toString)}"
    for r in deps do
      if !reached.contains r then
        reached := reached.insert r
        stack := stack.push r
  let coll := ((CollectAxioms.collect root |>.run env).run {}).2
  unless coll.visited.size == reached.size && coll.axioms.size == axs.size do
    throw <| IO.userError s!"different counts {root} {coll.visited.size} {reached.size}"
  for n in reached do
    unless coll.visited.contains n do throw <| IO.userError s!"disagreement {root} {n}"
  for n in coll.axioms do
    unless axs.contains n do throw <| IO.userError s!"different axiom {root} {n}"
  IO.println s!"result\t{root}\t{mods.size}\t{nLocal}\t{reached.size}\t{coll.axioms}"

def main (args : List String) : IO Unit := do
  let target :: file :: roots := args | throw <| IO.userError "target file roots"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := target.toName}] {}
  let mods := (← IO.FS.lines file).map String.toName
  let members := NameSet.ofArray mods
  let mut src : NameMap Name := {}
  let mut count := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throw <| IO.userError s!"missing module {m}"
    let d := env.header.moduleData[idx]!
    for c in d.constants do
      count := count+1
      if c.isUnsafe || c.isPartial || c.isAxiom then
        IO.println s!"flag\t{m}\t{c.name}\tunsafe={c.isUnsafe}\tpartial={c.isPartial}\tassumed={c.isAxiom}"
        if c.isAxiom || c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe declaration or axiom {c.name}"
      let some owner := env.getModuleIdxFor? c.name | throw <| IO.userError s!"no owner {c.name}"
      let chosen := env.header.modules[owner]!.module
      unless members.contains chosen do throw <| IO.userError s!"external shadowing {c.name}"
      let some defn := env.find? c.name | throw <| IO.userError s!"missing {c.name}"
      unless defn.type == c.type do throw <| IO.userError s!"mismatched type {c.name}"
      if let some old := src.find? c.name then
        IO.println s!"duplicate\t{m}\t{c.name}\t{old}"
      else
        src := src.insert c.name chosen
    IO.println s!"module\t{m}\t{d.constants.size}\t{String.intercalate " " (d.imports.toList.map (·.module.toString))}"
  IO.println s!"inputs\t{mods.size}\t{count}"
  for r in roots do inspect env src r.toName
  IO.println "OK"
