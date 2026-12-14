import DomBuild

/-! Arbitrary gap position and two independent vertical offsets per column.
    The gap follows k columns. Column numbers run from 0 to m-1. -/
noncomputable section
namespace Domino.Free
open Domino.Build Set Independent101
variable {m k : ℕ} {Z : ℝ} {a b : Fin m → ℝ}

structure Allowed (Z : ℝ) (k : ℕ) (a b : Fin m → ℝ) : Prop where
  left : 1 ≤ k
  right : k < m
  low : ∀ i, 0 ≤ a i
  high : ∀ i, 0 ≤ b i
  pair : ∀ i, a i+b i ≤ Z-2
  near : ∀ i, i.val+1=k ∨ i.val=k → a i=0 ∧ b i=0

def column (Z : ℝ) (k : ℕ) (i : Fin m) : ℝ :=
  (i.val : ℝ) + if i.val < k then 0 else gap Z

def bottom (Z : ℝ) (a b : Fin m → ℝ) (i : Wall m) : ℝ :=
  if i.2 then Z-1-b i.1 else a i.1

def brick (Z : ℝ) (k : ℕ) (a b : Fin m → ℝ) (i : Wall m) : Tile :=
  ⟨column Z k i.1,bottom Z a b i,0⟩

def centerX (Z : ℝ) (k : ℕ) : ℝ := k + gap Z / 2

def diamond (Z : ℝ) (k : ℕ) : Tile :=
  ⟨centerX Z k,Z/2-Real.sqrt 2/2, Real.pi/4⟩

def tiles (Z : ℝ) (k : ℕ) (a b : Fin m → ℝ) : Sum (Wall m) Unit → Tile :=
  Sum.elim (brick Z k a b) (fun _ => diamond Z k)

theorem diamond_shape {p : ℝ × ℝ} (hp : p ∈ Wheel.square 1 (diamond Z k)) :
    |p.1-centerX Z k|+|p.2-Z/2| ≤ Real.sqrt 2/2 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hp
  have s := Real.sqrt_nonneg 2
  have a := mul_nonneg hu.1 s
  have b := mul_nonneg hv.1 s
  have c := mul_le_mul_of_nonneg_right hu.2 s
  have d := mul_le_mul_of_nonneg_right hv.2 s
  simp only [Wheel.point,diamond,Real.cos_pi_div_four,Real.sin_pi_div_four]
  rw [abs_eq_max_neg,abs_eq_max_neg]
  rw [max_def,max_def]
  split_ifs <;> linarith only [a,b,c,d]

theorem diamond_box (h : Allowed Z k a b) (lo : 2 ≤ Z) (hi : Z ≤ 2+Real.sqrt 2) :
    Wheel.square 1 (diamond Z k) ⊆ Box (m+gap Z) Z := by
  intro p hp
  have e := diamond_shape hp
  have x := abs_le.mp (show |p.1-centerX Z k| ≤ Real.sqrt 2/2 by linarith [abs_nonneg (p.2-Z/2)])
  have y := abs_le.mp (show |p.2-Z/2| ≤ Real.sqrt 2/2 by linarith [abs_nonneg (p.1-centerX Z k)])
  have left : (1:ℝ) ≤ k := by exact_mod_cast h.left
  have right : (k:ℝ)+1 ≤ m := by exact_mod_cast h.right
  have g : 0 ≤ gap Z := by unfold gap; linarith
  unfold centerX at x
  unfold Box
  simp only [mem_setOf_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [x.1,x.2,y.1,y.2,rtRange.2]

theorem brick_box (h : Allowed Z k a b) (hi : Z ≤ 2+Real.sqrt 2)
    (i : Wall m) : Wheel.square 1 (brick Z k a b i) ⊆ Box (m+gap Z) Z := by
  rintro p ⟨u,v,hu,hv,rfl⟩
  have bound : (i.1.val:ℝ)+1 ≤ m := by exact_mod_cast i.1.isLt
  have start : 0 ≤ (i.1.val:ℝ) := by positivity
  have g : 0 ≤ gap Z := by unfold gap; linarith
  simp only [Box,mem_setOf_eq,Wheel.point,brick,Real.cos_zero,Real.sin_zero,
    mul_one,mul_zero,sub_zero,add_zero]
  constructor
  · unfold column
    split_ifs <;> linarith [hu.1]
  constructor
  · unfold column
    split_ifs <;> linarith [hu.2]
  unfold bottom
  split_ifs <;> constructor <;> linarith [hv.1,hv.2,h.low i.1,h.high i.1,h.pair i.1]

theorem brick_open {p : ℝ × ℝ} {i : Wall m}
    (hp : p ∈ interior (Wheel.square 1 (brick Z k a b i))) :
    column Z k i.1 < p.1 ∧ p.1 < column Z k i.1+1 ∧
    bottom Z a b i < p.2 ∧ p.2 < bottom Z a b i+1 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Wheel.open_point hp
  simp only [Wheel.point,brick,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,sub_zero,add_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [hu.1,hu.2,hv.1,hv.2]

end Domino.Free
