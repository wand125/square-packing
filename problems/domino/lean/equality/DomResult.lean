import DomComplete

/-! A single interval for both parities, and the case of ten pieces. -/
noncomputable section
namespace Domino
open Set
variable {m : ℕ} {a Z : ℝ}

theorem even_iff (hm : 1 ≤ m) (ha : 0 < a)
    (lo : 2*a ≤ Z) (hi : Z ≤ a*(5*Real.sqrt 2/2-1)) (W : ℝ) :
    (∃ x y θ : Fin (2*m) → ℝ,
      let S := fun i : Fin (2*m) => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ↔ a*m ≤ W :=
  (coordinates (2*m) a W Z).symm.trans (even_rule hm ha lo hi W)

theorem even_minimum (hm : 1 ≤ m) (ha : 0 < a)
    (lo : 2*a ≤ Z) (hi : Z ≤ a*(5*Real.sqrt 2/2-1)) :
    IsLeast {W : ℝ |
      ∃ x y θ : Fin (2*m) → ℝ,
      let S := fun i : Fin (2*m) => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))} (a*m) :=
  ⟨(even_iff hm ha lo hi _).mpr le_rfl,
   fun _ h => (even_iff hm ha lo hi _).mp h⟩

theorem odd_iff (hm : 2 ≤ m) (ha : 0 < a)
    (lo : 2*a ≤ Z) (hi : Z ≤ a*(5*Real.sqrt 2/2-1)) (W : ℝ) :
    (∃ x y θ : Fin (2*m+1) → ℝ,
      let S := fun i : Fin (2*m+1) => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ↔ min (a*(m+1)) (a*(m+2+Real.sqrt 2)-Z) ≤ W :=
  (coordinates (2*m+1) a W Z).symm.trans (odd_rule hm ha lo hi W)

theorem odd_minimum (hm : 2 ≤ m) (ha : 0 < a)
    (lo : 2*a ≤ Z) (hi : Z ≤ a*(5*Real.sqrt 2/2-1)) :
    IsLeast {W : ℝ |
      ∃ x y θ : Fin (2*m+1) → ℝ,
      let S := fun i : Fin (2*m+1) => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))} (min (a*(m+1)) (a*(m+2+Real.sqrt 2)-Z)) :=
  ⟨(odd_iff hm ha lo hi _).mpr le_rfl,
   fun _ h => (odd_iff hm ha lo hi _).mp h⟩

theorem ten_free_iff (ha : 0 < a) (L : ℝ) :
    (∃ x y θ : Fin 10 → ℝ,
      let S := fun i : Fin 10 => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (2*L) ∧ 0 ≤ p.2 ∧ p.2 ≤ L}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ↔ a*(5/2) ≤ L :=
  (coordinates 10 a (2*L) L).symm.trans (ten ha L)

theorem ten_free_minimum (ha : 0 < a) :
    IsLeast {L : ℝ |
      ∃ x y θ : Fin 10 → ℝ,
      let S := fun i : Fin 10 => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (2*L) ∧ 0 ≤ p.2 ∧ p.2 ≤ L}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))} (a*(5/2)) :=
  ⟨(ten_free_iff ha _).mpr le_rfl,
   fun _ h => (ten_free_iff ha _).mp h⟩

end Domino
