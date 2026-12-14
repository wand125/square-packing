import MeshSquare
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! The witness for a hit is an index in a single finite type.
No two disjoint interiors can claim the same index. -/
noncomputable section
namespace Stagger
variable {m k : ℕ} {a p W H : ℝ} {P : Square}

abbrev Sites (m k : ℕ) := (Fin ((k+2)/2) × Fin (m-1)) ⊕ (Fin ((k+1)/2) × Fin m)

def site (a p : ℝ) : Sites m k → ℝ × ℝ
  | .inl (r,i) => mark a p (i.val+1) (d+(2*r.val:ℕ)*q)
  | .inr (r,i) => mark a p (i.val+1/2) (d+(2*r.val+1:ℕ)*q)

def capacity (m k : ℕ) := ((k+2)/2)*(m-1) + ((k+1)/2)*m

theorem count (m k : ℕ) : Fintype.card (Sites m k) = capacity m k := by
  simp [Sites,capacity]

theorem site_in (m2 : 2 ≤ m) (ha : 0 < a) (p0 : 0 < p) (p1 : p < 1)
    (w : a*p*m = W) (z : H ≤ a*(2*d+k*q)) (sub : P.box a ⊆ Rectangle W H) :
    ∃ t : Sites m k, site a p t ∈ interior (P.box a) := by
  obtain ⟨le,ri,bo,top⟩ := walls ha sub
  have h1 : h P.c P.s ≤ p*(P.x/(a*p)) := by
    rw [show p*(P.x/(a*p)) = P.x/a by field_simp]
    exact (le_div_iff₀ ha).mpr (by linarith only [le])
  have h2 : h P.c P.s ≤ p*((m:ℝ)-P.x/(a*p)) := by
    rw [show p*((m:ℝ)-P.x/(a*p))=(a*p*m-P.x)/a by field_simp]
    exact (le_div_iff₀ ha).mpr (by linarith only [ri,w])
  have h3 : h P.c P.s ≤ P.y/a := (le_div_iff₀ ha).mpr (by linarith only [bo])
  have h4 : P.y/a + h P.c P.s ≤ 2*d+k*q := by
    rw [← le_sub_iff_add_le]
    exact (div_le_iff₀ ha).mpr (by linarith only [top,z])
  obtain ⟨j,jk,hit⟩ := capture m2 P.unit p0 p1 h1 h2 h3 h4
  unfold GoodRow at hit
  split at hit
  · obtain ⟨i,ip,im,e⟩ := hit
    refine ⟨Sum.inl (⟨j/2,by omega⟩,⟨i-1,by omega⟩),?_⟩
    change mark a p (((i-1:ℕ):ℝ)+1) (d+(2*(j/2):ℕ)*q) ∈ _
    rw [show 2*(j/2) = j by omega,Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one,sub_add_cancel]
    exact inside_mark ha p0 e
  · obtain ⟨i,im,e⟩ := hit
    refine ⟨Sum.inr (⟨j/2,by omega⟩,⟨i,im⟩),?_⟩
    change mark a p (i+1/2) (d+(2*(j/2)+1:ℕ)*q) ∈ _
    rw [show 2*(j/2)+1 = j by omega]
    exact inside_mark ha p0 e

/-- A strict width bound and a weak height bound suffice, even for closed
squares of arbitrary orientation and size a > 0 that may touch. -/
theorem grid_bound {ι : Type} [Fintype ι] (m2 : 2 ≤ m)
    (ha : 0 < a) (small : W < a*m) (z : H ≤ a*(2*d+k*q))
    (S : ι → Square) (pack : Packing a W H S) : Fintype.card ι ≤ capacity m k := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i⟩ := h
    have w := width_pos ha (pack.1 i)
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    let p := W/(a*m)
    have p0 : 0 < p := by unfold p; positivity
    have p1 : p < 1 := (div_lt_iff₀ (by positivity : 0 < a*m)).mpr (by simpa)
    have eq : a*p*m = W := by unfold p; field_simp
    have hit (u : ι) := site_in m2 ha p0 p1 eq z (pack.1 u)
    choose t ht using hit
    have inj : Function.Injective t := by
      intro i j e
      by_contra ne
      have v := ht i
      rw [e] at v
      exact Set.disjoint_left.mp (pack.2 i j ne) v (ht j)
    rw [← count]
    exact Fintype.card_le_of_injective t inj

end Stagger
