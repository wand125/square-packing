import DomModel

/-! Leave a gap after the first column. The gap narrows by precisely
the amount by which the two boundary rows separate vertically. -/
noncomputable section
namespace Domino.Build
open Set Independent101
variable {m : ℕ} {Z : ℝ}
abbrev Wall (m : ℕ) := Fin m × Bool

def gap (Z : ℝ) := 2 + Real.sqrt 2 - Z
def cx (Z : ℝ) := 1 + gap Z / 2
def diamond (Z : ℝ) : Tile := ⟨cx Z,Z/2-Real.sqrt 2/2, Real.pi/4⟩

def front (Z : ℝ) (j : Fin m) := (j.val : ℝ) + if j.val=0 then 0 else gap Z
def base (Z : ℝ) (b : Bool) : ℝ := if b then Z-1 else 0
def brick (Z : ℝ) (i : Wall m) : Tile := ⟨front Z i.1,base Z i.2,0⟩
def tiles (m : ℕ) (Z : ℝ) : Sum (Wall m) Unit → Tile := Sum.elim (brick Z) (fun _ => diamond Z)

theorem gap_pos (hi : Z ≤ 5*Real.sqrt 2/2-1) : 0 < gap Z := by
  unfold gap
  linarith [rtRange.2]

theorem diamond_shape {p : ℝ × ℝ} (hp : p ∈ Wheel.square 1 (diamond Z)) :
    |p.1-cx Z|+|p.2-Z/2| ≤ Real.sqrt 2/2 := by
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

theorem diamond_box (hm : 2 ≤ m) (lo : 1+Real.sqrt 2 ≤ Z)
    (hi : Z ≤ 5*Real.sqrt 2/2-1) :
    Wheel.square 1 (diamond Z) ⊆ Box (m+gap Z) Z := by
  intro p hp
  have e := diamond_shape hp
  have x := abs_le.mp (show |p.1-cx Z| ≤ Real.sqrt 2/2 by linarith [abs_nonneg (p.2-Z/2)])
  have y := abs_le.mp (show |p.2-Z/2| ≤ Real.sqrt 2/2 by linarith [abs_nonneg (p.1-cx Z)])
  have w : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold cx at x
  unfold Box
  simp only [mem_setOf_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [x.1,x.2,y.1,y.2,gap_pos hi,rtRange.2]

theorem gap_order (hi : Z ≤ 5*Real.sqrt 2/2-1) {i j : Fin m} (cmp : i.val < j.val) :
    front Z i+1 ≤ front Z j := by
  have ik : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast cmp
  unfold front
  rw [if_neg (show j.val ≠ 0 by omega)]
  split_ifs <;> linarith [gap_pos hi]

theorem brick_box (lo : 1+Real.sqrt 2 ≤ Z) (hi : Z ≤ 5*Real.sqrt 2/2-1)
    (i : Wall m) : Wheel.square 1 (brick Z i) ⊆ Box (m+gap Z) Z := by
  rintro p ⟨u,v,hu,hv,rfl⟩
  have k : (i.1.val:ℝ)+1 ≤ m := by exact_mod_cast i.1.isLt
  have g : 0 ≤ (i.1.val:ℝ) := by positivity
  simp only [Box,mem_setOf_eq,Wheel.point,brick,Real.cos_zero,Real.sin_zero,
    mul_one,mul_zero,sub_zero,add_zero]
  constructor
  · unfold front
    split_ifs <;> linarith [hu.1,gap_pos hi]
  constructor
  · unfold front
    split_ifs <;> linarith [hu.2,gap_pos hi]
  unfold base
  split_ifs <;> constructor <;> linarith [hv.1,hv.2,rtRange.1]

theorem brick_open {p : ℝ × ℝ} {i : Wall m} (hp : p ∈ interior (Wheel.square 1 (brick Z i))) :
    front Z i.1 < p.1 ∧ p.1 < front Z i.1+1 ∧ base Z i.2 < p.2 ∧ p.2 < base Z i.2+1 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Wheel.open_point hp
  simp only [Wheel.point,brick,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,sub_zero,add_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem brick_pair (lo : 1+Real.sqrt 2 ≤ Z) (hi : Z ≤ 5*Real.sqrt 2/2-1)
    {i j : Wall m} (ne : i ≠ j) :
    Disjoint (interior (Wheel.square 1 (brick Z i))) (interior (Wheel.square 1 (brick Z j))) := by
  rw [disjoint_left]
  rintro p hp hq
  obtain ⟨a,b,c,d⟩ := brick_open hp
  obtain ⟨e,f,g,h⟩ := brick_open hq
  rcases lt_trichotomy i.1.val j.1.val with s|s|s
  · linarith [gap_order hi (i:=i.1) (j:=j.1) s]
  · have hz : i.2 ≠ j.2 := fun z => ne (Prod.ext (Fin.ext s) z)
    unfold base at c d g h
    cases h1 : i.2 <;> cases h2 : j.2 <;>
      simp only [h1,h2,Bool.false_eq_true,↓reduceIte] at hz c d g h <;>
      first | contradiction | linarith [rtRange.1]
  linarith [gap_order hi (i:=j.1) (j:=i.1) s]

theorem brick_diamond (Z : ℝ) (i : Wall m) :
    Disjoint (interior (Wheel.square 1 (brick Z i))) (interior (Wheel.square 1 (diamond Z))) := by
  rw [disjoint_left]
  rintro p hp hq
  obtain ⟨a,b,c,d⟩ := brick_open hp
  have bound := diamond_shape (interior_subset hq)
  have x : gap Z/2 < |p.1-cx Z| := by
    by_cases h : i.1.val = 0
    · simp only [front,h,if_true,Nat.cast_zero] at b
      apply lt_of_lt_of_le _ (neg_le_abs _)
      unfold cx
      linarith
    unfold front at a
    rw [if_neg h] at a
    have g : (1:ℝ) ≤ i.1.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    apply lt_of_lt_of_le _ (le_abs_self _)
    unfold cx
    linarith
  have y : Z/2-1 < |p.2-Z/2| := by
    unfold base at c d
    split_ifs at c d
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  unfold gap at x
  linarith only [x,y,bound]

end Domino.Build
