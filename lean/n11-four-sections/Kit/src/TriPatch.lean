import TriMove
import TriDecode

namespace S11.Tri

open Layers

/-- Separate fields of width w into 25-bit lanes using at most eight stages. -/
def spread (w : Nat) : Nat → Nat → Nat
  | 0,x => x
  | d+1,x =>
    let k := Nat.shiftLeft 1 d
    let gaps := (Nat.shiftLeft 1 6400 - 1) / (Nat.shiftLeft 1 (50*k) - 1)
    let low := Nat.land x (gaps * (Nat.shiftLeft 1 (w*k) - 1))
    spread w d (low + (Nat.xor low x <<< ((25-w)*k)))

private def offsets (a b s w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,v =>
    let p := read v 0 b
    let len := a + read v b s
    let body := v >>> (b+s)
    let tail := offsets a b s w k (body >>> len)
    (read body 0 len + tail) <<< (p*w)

def renew (h x v : Nat) : Nat :=
  let k := read v 0 8
  if v = 0 then x else if k = 0 then v >>> 8 else
  let w := read v 29 5
  let u := offsets (read v 8 13) (read v 21 4) (read v 25 4) w k (v >>> 34)
  x + ((if w = 25 then u else spread w 8 u) <<< (if h = 8 then 24 else 1))

def restore (s : Pack) (i : Nat) : List (Nat × List Nat) → Pack
  | [] => s
  | h::t =>
    if Nat.beq i h.1 then
      let r := fun (k x : Nat) => renew k x (h.2[k]?.getD 0)
      {s with xl:=r 0 s.xl, xu:=r 1 s.xu, yb:=r 2 s.yb, yu:=r 3 s.yu,
              pl:=r 4 s.pl, pu:=r 5 s.pu, dl:=r 6 s.dl, du:=r 7 s.du, gone:=r 8 s.gone}
    else restore s i t

def revived (s : Board) (rows : List (Nat × List Nat)) : Board :=
  fun i => restore (s i) i rows

/-- Each instruction is tested at the current state. At zero we compare all columns.
    The proposed target can guide decoding, but is never a premise of a geometric test. -/
def replay (n : Nat) (target : Board) (book : Nat) : Nat → Nat → Board → Nat → List Group → Bool
  | 0,_,s,_,_ => (List.range 12).all fun i => decide (s i = target i)
  | q+1,v,s,addr,gs =>
    let e := decodeTo target addr gs book v s
    e.ok n s && replay n target book q e.tail (e.next n s) e.address e.groups

theorem replay_sound {n : Nat} {s t : Board} {b q v addr : Nat} {gs : List Group} {x u}
    (hn : 0 < n) (hu : n ≤ 320) (h : replay n t b q v s addr gs = true)
    (a : Admitted Fits x u) (f : Frame n x u s) : Frame n x u t := by
  induction q generalizing s v addr gs with
  | zero =>
    rw [replay] at h
    intro i hi
    have e : s i = t i := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi.1))
    rw [← e]
    exact f i hi
  | succ q ih =>
    let e := decodeTo t addr gs b v s
    change (e.ok n s && replay n t b q e.tail (e.next n s) e.address e.groups) = true at h
    rw [Bool.and_eq_true] at h
    exact ih h.2 (step_frame (e:=e) hn hu h.1 a f)

def advance {n : Nat} (z : Live n) (rows : List (Nat × List Nat)) (b q v : Nat)
    (h : replay n (revived z.out rows) b q v z.out 0 [] = true) : Live n :=
  ⟨revived z.out rows,z.pos,z.cap,fun a => replay_sound z.pos z.cap h a (z.kept a)⟩

end S11.Tri
