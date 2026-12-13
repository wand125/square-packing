import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Data.Real.Archimedean

/-! Unit triangular mesh in the coordinates of the two edges through a vertex.
A and B are the projections of those edges onto the first square axis.
C and D are their projections onto the second square axis. -/
noncomputable section
namespace EquiGrid
def q : ℝ := Real.sqrt 3 / 2
def d : ℝ := (1+2*q)/3
def half (a b : ℝ) := (|a|+|b|)/2

theorem qq : q^2 = 3/4 := by
  unfold q
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem qpos : 0 < q := by unfold q; positivity
theorem qlo : 43/50 < q := by nlinarith [qpos,qq]
theorem qhi : q < 867/1000 := by nlinarith [qq]
theorem dpos : 0 < d := by unfold d; linarith [qlo]
theorem dhi : d < 457/500 := by unfold d; linarith [qhi]
theorem edgeRange : d-1/2 < q/2 := by linarith [dhi,qlo]

def Dir (a b : ℝ) := a^2-a*b+b^2=q^2

structure Frame (A B C D : ℝ) : Prop where
  u : Dir A B
  v : Dir C D
  l : A^2+C^2=1
  r : B^2+D^2=1
  t : (A-B)^2+(C-D)^2=1

variable {A B C D : ℝ}

theorem Frame.swap (f : Frame A B C D) : Frame B A D C := by
  have h := f.u
  have k := f.v
  unfold Dir at *
  exact ⟨by unfold Dir; linarith,by unfold Dir; linarith,f.r,f.l,by linarith [f.t]⟩

theorem Frame.turn (f : Frame A B C D) : Frame (B-A) (-A) (D-C) (-C) := by
  have h := f.u
  have k := f.v
  unfold Dir at *
  exact ⟨by unfold Dir; linarith,by unfold Dir; linarith,by linarith [f.t],by linarith [f.l],by linarith [f.r]⟩

theorem comp (e : A^2+C^2=1) : |A| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg C]

theorem halflo (e : A^2+C^2=1) : 1/2 ≤ half A C := by
  unfold half
  nlinarith [sq_abs A,sq_abs C,abs_nonneg A,abs_nonneg C,
    mul_nonneg (abs_nonneg A) (abs_nonneg C)]

/-- The two coordinates x,y of the center use the oblique unit basis.
The third barycentric coordinate is n-x-y. -/
def At (A B C D x y i j : ℝ) : Prop :=
  |A*(i-x)+B*(j-y)| ≤ 1/2 ∧ |C*(i-x)+D*(j-y)| ≤ 1/2

def Marked (n : ℕ) (A B C D x y : ℝ) : Prop :=
  ∃ i j k : ℕ, i+j+k=n ∧ At A B C D x y i j

theorem unturn {n : ℕ} {x y z : ℝ} (sm : x+y+z=n)
    (hit : Marked n (B-A) (-A) (D-C) (-C) y z) : Marked n A B C D x y := by
  obtain ⟨i,j,k,h,v,w⟩ := hit
  have e : (k:ℝ)-x = -((i:ℝ)-y)-((j:ℝ)-z) := by
    have hi : (i:ℝ)+j+k=n := by exact_mod_cast h
    linarith
  refine ⟨k,i,j,by omega,?_⟩
  unfold At
  rw [e,show A*(-((i:ℝ)-y)-(j-z))+B*(i-y)=(B-A)*(i-y)+ -A*(j-z) by ring,
    show C*(-((i:ℝ)-y)-(j-z))+D*(i-y)=(D-C)*(i-y)+ -C*(j-z) by ring]
  exact ⟨v,w⟩

end EquiGrid
