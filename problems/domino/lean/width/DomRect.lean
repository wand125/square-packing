import DomBuild
import DomGenCount
import DomLongJoin

noncomputable section
namespace Domino
open Set Tn5 Independent101
variable {m : ℕ} {a W Z : ℝ}

theorem unit_upper (hm : 2 ≤ m) (lo : 1+Real.sqrt 2 ≤ Z) (hi : Z ≤ 4-Real.sqrt 2) :
    Fits (2*m+1) 1 ((m:ℝ)+2+Real.sqrt 2-Z) Z := by
  have eq : (m:ℝ)+2+Real.sqrt 2-Z = m + Build.gap Z := by unfold Build.gap;ring
  rw [eq]
  have hf : Placed 1 (m+Build.gap Z) Z (Build.tiles m Z) := by
    constructor
    · rintro (i|_)
      · exact Build.brick_box lo hi i
      exact Build.diamond_box hm lo hi
    rintro (i|_) (j|_) ne
    · exact Build.brick_pair lo hi (fun e => ne (congrArg Sum.inl e))
    · exact Build.brick_diamond Z i
    · exact (Build.brick_diamond Z j).symm
    exact (ne (congrArg Sum.inr (Subsingleton.elim _ _))).elim
  have n : Fintype.card (Sum (Build.Wall m) Unit) = 2*m+1 := by
    simp [Build.Wall,Nat.mul_comm]
  let e := (Fintype.equivFinOfCardEq n).symm
  exact ⟨Build.tiles m Z ∘ e,fun i => hf.1 (e i),
    fun i j ne => hf.2 (e i) (e j) (e.injective.ne ne)⟩

theorem unit_width (lo : 1+Real.sqrt 2 ≤ Z) (hi : Z ≤ 4-Real.sqrt 2)
    (row : RowWide) (twin : TwinBound) (g : Fits (2*m+1) 1 W Z) :
    (m:ℝ)+2+Real.sqrt 2-Z ≤ W := by
  by_contra! h
  obtain ⟨S,f⟩ := unit_model g
  obtain ⟨l,u,t⟩ := f.counts twin (Fintype.card_fin _) lo hi h
  exact h.not_ge (f.block lo hi row l u t)

theorem unit_rectangle (hm : 2 ≤ m) (lo : 1+Real.sqrt 2 ≤ Z)
    (hi : Z ≤ 4-Real.sqrt 2) (row : RowWide) (twin : TwinBound) (W : ℝ) :
    Fits (2*m+1) 1 W Z ↔ (m:ℝ)+2+Real.sqrt 2-Z ≤ W :=
  ⟨unit_width lo hi row twin,fun w => (unit_upper hm lo hi).larger w le_rfl⟩

theorem rectangle (hm : 2 ≤ m) (ha : 0 < a)
    (lo : a*(1+Real.sqrt 2) ≤ Z) (hi : Z ≤ a*(4-Real.sqrt 2))
    (row : RowWide) (twin : TwinBound) (W : ℝ) :
    Fits (2*m+1) a W Z ↔ a*(m+2+Real.sqrt 2) ≤ W+Z := by
  have l := (le_div_iff₀ ha).mpr (by linarith only [lo] : (1+Real.sqrt 2)*a ≤ Z)
  have h := (div_le_iff₀ ha).mpr (by linarith only [hi] : Z ≤ (4-Real.sqrt 2)*a)
  rw [normalize ha, unit_rectangle hm l h row twin]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ha, mul_comm]

theorem rectangle_minimum (hm : 2 ≤ m) (ha : 0 < a)
    (lo : a*(1+Real.sqrt 2) ≤ Z) (hi : Z ≤ a*(4-Real.sqrt 2)) (row : RowWide) (twin : TwinBound) :
    IsLeast {W : ℝ | Fits (2*m+1) a W Z} (a*(m+2+Real.sqrt 2)-Z) := by
  constructor
  · exact (rectangle hm ha lo hi row twin _).mpr (by linarith)
  intro W h
  exact sub_le_iff_le_add.mpr ((rectangle hm ha lo hi row twin W).mp h)

theorem nine_unit (row : RowWide) (twin : TwinBound) (L : ℝ) : Fits 9 1 (2*L) L ↔ H ≤ L := by
  have lo : 1+Real.sqrt 2 ≤ H := by unfold H;linarith [rtRange.2]
  have hi : H ≤ 4-Real.sqrt 2 := by unfold H;linarith [rtRange.2]
  constructor
  · intro g
    by_contra! h
    have low := unit_width (m:=4) lo hi row twin (W:=2*L) (g.larger le_rfl h.le)
    norm_num at low
    unfold H at low h
    linarith
  intro g
  apply (unit_upper (m:=4) (by decide) lo hi).larger _ g
  norm_num
  unfold H at *
  linarith

theorem nine (row : RowWide) (twin : TwinBound) (ha : 0 < a) (L : ℝ) :
    Fits 9 a (2*L) L ↔ a*(2+Real.sqrt 2/3) ≤ L := by
  rw [normalize ha,mul_div_assoc, nine_unit row twin,le_div_iff₀ ha]
  unfold H
  rw [mul_comm]

end Domino
