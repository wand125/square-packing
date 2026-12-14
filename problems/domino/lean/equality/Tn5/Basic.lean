import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

noncomputable section
namespace Tn5
def k : ℝ := Real.sqrt 2 / 2
structure Sq where
  x : ℝ
  y : ℝ
  c : ℝ
  s : ℝ

namespace Sq

def Unit (A : Sq) : Prop := A.c^2 + A.s^2 = 1 ∧ |A.s| ≤ A.c
def h (A : Sq) := (A.c + |A.s|)/2
def w (A : Sq) (u v : ℝ) := (|A.c*u+A.s*v| + |A.c*v-A.s*u|)/2
def Axis (A : Sq) (u v : ℝ) : Prop :=
  (u = A.c ∧ v = A.s) ∨ (u = -A.s ∧ v = A.c) ∨
  (u = -A.c ∧ v = -A.s) ∨ (u = A.s ∧ v = -A.c)
def Has (A : Sq) (x y : ℝ) : Prop :=
  |A.c*(x-A.x) + A.s*(y-A.y)| ≤ 1/2 ∧
  |A.c*(y-A.y) - A.s*(x-A.x)| ≤ 1/2
def Inn (A : Sq) (x y : ℝ) : Prop :=
  |A.c*(x-A.x) + A.s*(y-A.y)| < 1/2 ∧
  |A.c*(y-A.y) - A.s*(x-A.x)| < 1/2
def mirror (A : Sq) (L : ℝ) : Sq := ⟨L-A.x,A.y,A.c,-A.s⟩
end Sq

def Along (A B : Sq) (u v : ℝ) : Prop :=
  A.w u v + B.w u v ≤ u*(B.x-A.x) + v*(B.y-A.y)
def Sep (A B : Sq) : Prop :=
  ∃ u v : ℝ, (A.Axis u v ∨ B.Axis u v) ∧ Along A B u v

theorem k_pos : 0 < k := by unfold k; positivity
theorem k_sq : k^2 = 1/2 := by
  unfold k
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def Square (A : Sq) : Set (ℝ × ℝ) :=
  {p | ∃ u v : ℝ, |u| ≤ 1/2 ∧ |v| ≤ 1/2 ∧
    p = (A.x+A.c*u-A.s*v, A.y+A.s*u+A.c*v)}

end Tn5
