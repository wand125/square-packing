import PairNat
import Mathlib.Data.Real.Basic

namespace S11.Trial
/-- Inclusive bounds in millionths. -/
structure Box where
  l : Nat
  r : Nat
  b : Nat
  u : Nat
  deriving Repr, DecidableEq

def Box.bound (A : Box) : Prop :=
  A.l ≤ 3877084 ∧ A.r ≤ 3877084 ∧ A.b ≤ 3877084 ∧ A.u ≤ 3877084
def Box.valid (A : Box) : Prop := A.l ≤ A.r ∧ A.b ≤ A.u
/-- Centres in real millionths. The half-angle parameter p is unscaled. -/
structure Tile where
  x : ℝ
  y : ℝ
  p : ℝ

noncomputable section
def Tile.c (a : Tile) := (1-a.p*a.p)/(1+a.p*a.p)
def Tile.s (a : Tile) := (2*a.p)/(1+a.p*a.p)
def Box.holds (A : Box) (a : Tile) : Prop :=
  A.l ≤ a.x ∧ a.x ≤ A.r ∧ A.b ≤ a.y ∧ a.y ≤ A.u
def Tile.band (a : Tile) (n l h : Nat) : Prop :=
  (l : ℝ) ≤ n*a.p ∧ n*a.p ≤ (h : ℝ)
def onAxes (a b : Tile) : Prop :=
  let H := 500000 * (1+|a.c*b.c+a.s*b.s|+|a.c*b.s-a.s*b.c|)
  H ≤ |a.c*(a.x-b.x)+a.s*(a.y-b.y)| ∨ H ≤ |a.c*(a.y-b.y)-a.s*(a.x-b.x)|
def apart (a b : Tile) : Prop := onAxes a b ∨ onAxes b a

end
end S11.Trial
