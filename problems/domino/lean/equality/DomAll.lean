import DomSmall
import DomResult

/-! Exact widths for every positive number of tiles on a single closed strip of heights. -/
noncomputable section
namespace Domino
open Set
variable {n : ℕ} {a Z : ℝ}

def leastWidth (n : ℕ) (a Z : ℝ) : ℝ :=
  let m : ℝ := (n/2 : ℕ)
  if n = 1 then a
  else if n = 3 then 2*a
  else if n%2 = 0 then a*m
  else min (a*(m+1)) (a*(m+2+Real.sqrt 2)-Z)

theorem all_rule (hn : 1 ≤ n) (ha : 0 < a) (lo : 2*a ≤ Z)
    (hi : Z ≤ a*(5*Real.sqrt 2/2-1)) (W : ℝ) :
    Fits n a W Z ↔ leastWidth n a Z ≤ W := by
  by_cases small : n = 1
  · subst n
    exact one_rule ha lo W
  by_cases three : n = 3
  · subst n
    exact three_rule ha lo hi W
  unfold leastWidth
  simp only [if_neg small, if_neg three]
  by_cases even : n%2 = 0
  · rw [if_pos even]
    have e := even_rule (m:=n/2) (by omega) ha lo hi W
    rw [show 2*(n/2)=n by omega] at e
    exact e
  rw [if_neg even]
  have e := odd_rule (m:=n/2) (by omega) ha lo hi W
  rw [show 2*(n/2)+1=n by omega] at e
  exact e

theorem all_iff (hn : 1 ≤ n) (ha : 0 < a) (lo : 2*a ≤ Z)
    (hi : Z ≤ a*(5*Real.sqrt 2/2-1)) (W : ℝ) :
    (∃ x y θ : Fin n → ℝ,
      let S := fun i : Fin n => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ↔ leastWidth n a Z ≤ W :=
  (coordinates n a W Z).symm.trans (all_rule hn ha lo hi W)

theorem all_minimum (hn : 1 ≤ n) (ha : 0 < a)
    (lo : 2*a ≤ Z) (hi : Z ≤ a*(5*Real.sqrt 2/2-1)) :
    IsLeast {W : ℝ |
      ∃ x y θ : Fin n → ℝ,
      let S := fun i : Fin n => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))}
      (let m : ℝ := (n/2 : ℕ)
       if n = 1 then a
       else if n = 3 then 2*a
       else if n%2 = 0 then a*m
       else min (a*(m+1)) (a*(m+2+Real.sqrt 2)-Z)) :=
  ⟨(all_iff hn ha lo hi _).mpr le_rfl,
   fun _ h => (all_iff hn ha lo hi _).mp h⟩

end Domino
