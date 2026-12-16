import TriSpec
import TriDigit

namespace S11.Tri

/-- Tags occupy consecutive runs [0,c0), [c0,m). -/
structure Pack where
  m : Nat
  c0 : Nat
  schedule : Nat
  kl : Nat
  ku : Nat
  xl : Nat
  xu : Nat
  yb : Nat
  yu : Nat
  pl : Nat
  pu : Nat
  dl : Nat
  du : Nat
  gone : Nat
deriving DecidableEq

abbrev Board := Nat → Pack
def Pack.tag (s : Pack) (p : Nat) : Nat :=
  if Nat.blt p s.c0 then 0 else 1
def Pack.lo (s : Pack) (p : Nat) := readDigit s.kl p
def Pack.hi (s : Pack) (p : Nat) := limit - readDigit s.ku p
def Pack.box (s : Pack) (p : Nat) : Oct :=
  ⟨readDigit s.xl p,limit-readDigit s.xu p,readDigit s.yb p,limit-readDigit s.yu p,
   readDigit s.pl p,limit-readDigit s.pu p,readDigit s.dl p,limit-readDigit s.du p⟩

structure Group where
  l : Nat
  h : Nat
  box : Oct

structure Command where
  i : Nat
  j : Nat
  slot : Nat
  clip : Bool
  out : Oct
  groups : List Group
  tail : Nat

/-- The arguments are book, packed words and the board before the command. -/
abbrev Decode := Nat → Nat → Board → Command

end S11.Tri
