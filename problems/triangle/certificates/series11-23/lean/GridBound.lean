import GridPosition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-! A lower bound for every triangular number plus one, and every larger
finite cardinality. No external mesh certificate is used. -/
noncomputable section
namespace EquiGrid

abbrev Sites (m : ℕ) := Σ k : Fin m, Fin k.val

def site {m : ℕ} (r : ℝ) (p : Sites m) : ℝ × ℝ :=
  point r (p.1.val-1-p.2.val) p.2.val

theorem count (m : ℕ) : Fintype.card (Sites m) = m*(m-1)/2 := by
  unfold Sites
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun x : ℕ => x) m).trans (Finset.sum_range_id m)

theorem site_in {m : ℕ} (hm : 2 ≤ m) {P : Square} {a L r : ℝ}
    (ha : 0 < a) (f : P.box a ⊆ Triangle L) (hr : 0 < r)
    (h : r < a) (w : L ≤ r*length (m-2)) :
    ∃ p : Sites m, site r p ∈ interior (P.box a) := by
  obtain ⟨i,j,k,t,v⟩ := captured ha f hr h w
  let p : Fin m := ⟨i+j+1,by omega⟩
  refine ⟨⟨p,⟨j,by unfold p; dsimp; omega⟩⟩,?_⟩
  change point r (i+j+1-1-j) j ∈ _
  rw [show i+j+1-1-j=i by omega]
  exact v

/-- All centers and directions are independent. The bound applies to closed
squares of side a with pairwise disjoint topological interiors. -/
theorem lower_bound {m : ℕ} (hm : 2 ≤ m) {ι : Type} [Fintype ι]
    (many : m*(m-1)/2 < Fintype.card ι) {a L : ℝ}
    (ha : 0 < a) (P : ι → Square) (pack : Packing a L P) :
    a*((m:ℝ)+2/Real.sqrt 3) ≤ L := by
  rw [← length_eq hm]
  by_contra! bad
  let r := max (a/2) (L/length (m-2))
  have g := length_pos (m-2)
  have hr : 0 < r := lt_of_lt_of_le (by linarith : 0 < a/2) (le_max_left _ _)
  have h : r < a := max_lt (by linarith) ((div_lt_iff₀ g).mpr bad)
  have w : L ≤ r*length (m-2) := (div_le_iff₀ g).mp (le_max_right _ _)
  have hit (i : ι) := site_in hm ha (pack.1 i) hr h w
  choose p hp using hit
  have inj : Function.Injective p := by
    intro i j e
    by_contra ne
    have t := hp i
    rw [e] at t
    exact Set.disjoint_left.mp (pack.2 i j ne) t (hp j)
  have small := Fintype.card_le_of_injective p inj
  rw [count] at small
  exact (not_lt_of_ge small) many

theorem fifty_six {a L : ℝ} (ha : 0 < a) (P : Fin 56 → Square)
    (pack : Packing a L P) : a*(11+2/Real.sqrt 3) ≤ L := by
  simpa only [Nat.cast_ofNat] using
    lower_bound (m:=11) (by decide) (by simp) ha P pack

theorem sixty_seven {a L : ℝ} (ha : 0 < a) (P : Fin 67 → Square)
    (pack : Packing a L P) : a*(12+2/Real.sqrt 3) ≤ L := by
  simpa only [Nat.cast_ofNat] using
    lower_bound (m:=12) (by decide) (by simp) ha P pack

end EquiGrid
