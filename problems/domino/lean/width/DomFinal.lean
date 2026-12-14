import DomBridge

/-! Boundary contact is allowed. The angle of every closed square is arbitrary.
There is no hypothesis about the orientation or distribution of the pieces. -/
noncomputable section
namespace Domino
open Set
variable {m : ℕ} {a Z : ℝ}

theorem free_iff (ha : 0 < a) (L : ℝ) :
    (∃ x y θ : Fin 9 → ℝ,
      let S := fun i : Fin 9 => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (2*L) ∧ 0 ≤ p.2 ∧ p.2 ≤ L}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ↔ a*(2+Real.sqrt 2/3) ≤ L :=
  (coordinates 9 a (2*L) L).symm.trans (nine row_wide twin_bound ha L)

theorem free_minimum (ha : 0 < a) :
    IsLeast {L : ℝ |
      ∃ x y θ : Fin 9 → ℝ,
      let S := fun i : Fin 9 => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (2*L) ∧ 0 ≤ p.2 ∧ p.2 ≤ L}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))} (a*(2+Real.sqrt 2/3)) :=
  ⟨(free_iff ha _).mpr le_rfl,
   fun _ h => (free_iff ha _).mp h⟩

theorem width_iff (hm : 2 ≤ m) (ha : 0 < a)
    (lo : a*(1+Real.sqrt 2) ≤ Z) (hi : Z ≤ a*(4-Real.sqrt 2)) (W : ℝ) :
    (∃ x y θ : Fin (2*m+1) → ℝ,
      let S := fun i : Fin (2*m+1) => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ↔ a*(m+2+Real.sqrt 2)-Z ≤ W :=
  (coordinates (2*m+1) a W Z).symm.trans ((rectangle hm ha lo hi row_wide twin_bound W).trans sub_le_iff_le_add.symm)

theorem width_minimum (hm : 2 ≤ m) (ha : 0 < a)
    (lo : a*(1+Real.sqrt 2) ≤ Z) (hi : Z ≤ a*(4-Real.sqrt 2)) :
    IsLeast {W : ℝ |
      ∃ x y θ : Fin (2*m+1) → ℝ,
      let S := fun i : Fin (2*m+1) => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))} (a*(m+2+Real.sqrt 2)-Z) :=
  ⟨(width_iff hm ha lo hi _).mpr le_rfl,
   fun _ h => (width_iff hm ha lo hi _).mp h⟩

end Domino
