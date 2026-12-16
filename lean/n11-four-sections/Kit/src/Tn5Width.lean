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

variable {A B : Sq} {u v : ℝ}

theorem ltwo {a b : ℝ} (hs : a^2+b^2=1) :
    1/2 ≤ (|a|+|b|)/2 ∧ (|a|+|b|)/2 ≤ k := by
  have h : |a|^2+|b|^2=1 := by simpa only [sq_abs] using hs
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  constructor
  · nlinarith [mul_nonneg ha hb]
  · nlinarith [k_pos, k_sq, sq_nonneg (|a|-|b|)]

namespace Sq
theorem Unit.c_nonneg (hu : A.Unit) : 0 ≤ A.c := (abs_nonneg _).trans hu.2
theorem Unit.c_pos (hu : A.Unit) : 0 < A.c := by
  have h := abs_le.mp hu.2
  nlinarith [hu.1,hu.c_nonneg]
theorem Unit.c_le (hu : A.Unit) : A.c ≤ 1 := by nlinarith [hu.1,sq_nonneg A.s]
theorem Unit.h_lo (hu : A.Unit) : 1/2 ≤ A.h := by
  simpa only [h,abs_of_nonneg hu.c_nonneg] using (ltwo hu.1).1
theorem Unit.h_hi (hu : A.Unit) : A.h ≤ k := by
  simpa only [h,abs_of_nonneg hu.c_nonneg] using (ltwo hu.1).2
theorem Unit.frame (hu : A.Unit) (u v : ℝ) :
    (A.c*u+A.s*v)^2+(A.c*v-A.s*u)^2=u^2+v^2 := by
  linear_combination (u^2+v^2)*hu.1
theorem Unit.w_lo (hu : A.Unit) (hn : u^2+v^2=1) : 1/2 ≤ A.w u v :=
  (ltwo ((hu.frame u v).trans hn)).1
theorem Unit.w1 (hu : A.Unit) : A.w 1 0 = A.h := by
  simp [w,h,abs_of_nonneg hu.c_nonneg]
theorem Unit.w2 (hu : A.Unit) : A.w 0 1 = A.h := by
  simp [w,h,abs_of_nonneg hu.c_nonneg,add_comm]
theorem w_neg (A : Sq) (u v : ℝ) : A.w (-u) (-v) = A.w u v := by
  unfold w
  rw [show A.c*(-u)+A.s*(-v)=-(A.c*u+A.s*v) by ring,
      show A.c*(-v)-A.s*(-u)=-(A.c*v-A.s*u) by ring,abs_neg,abs_neg]
theorem Axis.norm (ha : A.Axis u v) (hu : A.Unit) : u^2+v^2=1 := by
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> nlinarith [hu.1]
theorem Axis.neg (ha : A.Axis u v) : A.Axis (-u) (-v) := by
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Axis]
end Sq

theorem Along.rev (hs : Along A B u v) : Along B A (-u) (-v) := by
  unfold Along at *
  rw [Sq.w_neg,Sq.w_neg]
  linarith
theorem Sep.symm (hs : Sep A B) : Sep B A := by
  obtain ⟨x,y,h,hxy⟩ := hs
  exact ⟨-x,-y,h.elim (fun h => .inr h.neg) (fun h => .inl h.neg),hxy.rev⟩
end Tn5
