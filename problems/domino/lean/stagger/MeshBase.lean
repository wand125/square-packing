import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Data.Real.Archimedean

/-! Normalised horizontal coordinates x have physical length p*x.
The vertical distances are actual distances. Every hit is strict. -/
noncomputable section
namespace Stagger

def q : ℝ := Real.sqrt 3 / 2
def d : ℝ := Real.sqrt 2 - 1/2
def h (c s : ℝ) := (|c|+|s|)/2
def Hit (c s x y : ℝ) : Prop :=
  |c*x+s*y| < 1/2 ∧ |-s*x+c*y| < 1/2
def At (c s p x y i j : ℝ) : Prop := Hit c s (p*(i-x)) (j-y)
def AR (m : ℕ) (c s p x y j : ℝ) : Prop :=
  ∃ i : ℕ, 0 < i ∧ i < m ∧ At c s p x y i j
def BR (m : ℕ) (c s p x y j : ℝ) : Prop :=
  ∃ i : ℕ, i < m ∧ At c s p x y (i+1/2) j

theorem qsq : q^2 = 3/4 := by
  unfold q
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem qpos : 0 < q := by unfold q; positivity
theorem qlo : 43/50 < q := by nlinarith [qpos,qsq]
theorem qhi : q < 7/8 := by nlinarith [qsq]
theorem dlo : 91/100 < d := by
  unfold d
  nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
theorem dhi : d < 1 := by
  unfold d
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

variable {c s x y : ℝ}

theorem comp (e : c^2+s^2=1) : |c| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg s]

theorem halflo (e : c^2+s^2=1) : 1/2 ≤ h c s := by
  unfold h
  nlinarith [sq_abs c,sq_abs s,abs_nonneg c,abs_nonneg s,
    mul_nonneg (abs_nonneg c) (abs_nonneg s)]

theorem turn (a : Hit s (-c) x y) : Hit c s x y := by
  rw [Hit,show s*x+ -c*y = -(-s*x+c*y) by ring,abs_neg,neg_neg] at a
  exact ⟨a.2,a.1⟩

theorem reverse (a : Hit (-c) (-s) x y) : Hit c s x y :=
  turn (turn a)

theorem flipx (a : Hit c (-s) x y) : Hit c s (-x) y := by
  rw [Hit,show c*(-x)+s*y = -(c*x+ -s*y) by ring,abs_neg,
    show -s*(-x)+c*y = - -s*x+c*y by ring]
  exact a

theorem flipy (a : Hit c (-s) x y) : Hit c s x (-y) := by
  rw [Hit,show c*x+s*(-y) = c*x+ -s*y by ring,
    show -s*x+c*(-y) = -(- -s*x+c*y) by ring,abs_neg]
  exact a

theorem revxy (a : Hit c s x y) : Hit c s (-x) (-y) := by
  rw [Hit,show c*(-x)+s*(-y) = -(c*x+s*y) by ring,abs_neg,
    show -s*(-x)+c*(-y) = -(-s*x+c*y) by ring,abs_neg]
  exact a

theorem ball (e : c^2+s^2=1) (z : x^2+y^2<1/4) : Hit c s x y := by
  have k : (c*x+s*y)^2+(-s*x+c*y)^2=x^2+y^2 := by linear_combination (x^2+y^2)*e
  rw [Hit,abs_lt,abs_lt]
  constructor <;> constructor <;> nlinarith [sq_nonneg (c*x+s*y),sq_nonneg (-s*x+c*y)]

end Stagger
