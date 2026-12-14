import EqFreeBase

noncomputable section
namespace Domino.Free
open Domino.Build Set Independent101
variable {m k : ℕ} {Z : ℝ} {a b : Fin m → ℝ}

theorem column_order (hi : Z ≤ 2+Real.sqrt 2) {i j : Fin m} (lt : i.val < j.val) :
    column Z k i+1 ≤ column Z k j := by
  have bound : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast lt
  have g : 0 ≤ gap Z := by unfold gap; linarith
  unfold column
  split_ifs <;> linarith

theorem brick_pair (h : Allowed Z k a b) (hi : Z ≤ 2+Real.sqrt 2)
    {i j : Wall m} (ne : i ≠ j) :
    Disjoint (interior (Wheel.square 1 (brick Z k a b i)))
      (interior (Wheel.square 1 (brick Z k a b j))) := by
  rw [disjoint_left]
  rintro p hp hq
  obtain ⟨x₁,x₂,y₁,y₂⟩ := brick_open hp
  obtain ⟨x₃,x₄,y₃,y₄⟩ := brick_open hq
  rcases lt_trichotomy i.1.val j.1.val with s|s|s
  · linarith only [x₂,x₃,column_order (k:=k) hi (i:=i.1) (j:=j.1) s]
  · have same : i.1=j.1 := Fin.ext s
    have diff : i.2 ≠ j.2 := fun z => ne (Prod.ext same z)
    unfold bottom at y₁ y₂ y₃ y₄
    rw [same] at y₁ y₂
    cases h₁ : i.2 <;> cases h₂ : j.2 <;>
      simp only [h₁,h₂,Bool.false_eq_true,↓reduceIte] at diff y₁ y₂ y₃ y₄ <;>
      first | contradiction | linarith only [y₁,y₂,y₃,y₄,h.pair j.1]
  linarith only [x₁,x₄,column_order (k:=k) hi (i:=j.1) (j:=i.1) s]

private theorem from_gap {i : Fin m} {x : ℝ}
    (l : column Z k i < x) (r : x < column Z k i+1) :
    gap Z/2 < |x-centerX Z k| ∧
    (¬(i.val+1=k ∨ i.val=k) → 1+gap Z/2 < |x-centerX Z k|) := by
  unfold column at l r
  unfold centerX
  by_cases lt : i.val < k
  · rw [if_pos lt] at r
    have ik : (i.val:ℝ)+1 ≤ k := by exact_mod_cast lt
    constructor
    · exact lt_of_lt_of_le (by linarith only [r,ik]) (neg_le_abs _)
    intro far
    have ik' : (i.val:ℝ)+2 ≤ k := by exact_mod_cast (show i.val+2 ≤ k by omega)
    exact lt_of_lt_of_le (by linarith only [r,ik']) (neg_le_abs _)
  rw [if_neg lt] at l
  have ik : (k:ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt lt
  constructor
  · exact lt_of_lt_of_le (by linarith only [l,ik]) (le_abs_self _)
  intro far
  have ik' : (k:ℝ)+1 ≤ i.val := by exact_mod_cast (show k+1 ≤ i.val by omega)
  exact lt_of_lt_of_le (by linarith only [l,ik']) (le_abs_self _)

theorem brick_diamond (h : Allowed Z k a b) (hi : Z ≤ 2+Real.sqrt 2) (i : Wall m) :
    Disjoint (interior (Wheel.square 1 (brick Z k a b i)))
      (interior (Wheel.square 1 (diamond Z k))) := by
  rw [disjoint_left]
  rintro p hp hq
  obtain ⟨l,r,c,d⟩ := brick_open hp
  have bound := diamond_shape (interior_subset hq)
  obtain ⟨x,far⟩ := from_gap l r
  by_cases adj : i.1.val+1=k ∨ i.1.val=k
  · obtain ⟨a₀,b₀⟩ := h.near i.1 adj
    have y : Z/2-1 < |p.2-Z/2| := by
      unfold bottom at c d
      rw [a₀,b₀] at c d
      split_ifs at c d
      · exact lt_of_lt_of_le (by linarith only [c]) (le_abs_self _)
      exact lt_of_lt_of_le (by linarith only [d]) (neg_le_abs _)
    unfold gap at x
    linarith only [x,y,bound]
  have g : 0 ≤ gap Z := by unfold gap; linarith
  linarith only [far adj,bound,g,rtRange.2,abs_nonneg (p.2-Z/2)]

end Domino.Free
