import DomClip
import DomFamily
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Domino
open Tn5 Set MeasureTheory

def asPay (A : Sq) (Z z : ℝ) : ℝ :=
  if z ≤ cut' A then 1 else if z < Z - cut' A then clip A (z-D) else 0

theorem generalEstimate {A : Sq} {Z z Y : ℝ} (u : A.Unit)
    (r : Z ≤ 4-Real.sqrt 2) (lo : A.h ≤ z) (e : |Y-A.y| = |D-z|) :
    0 ≤ asPay A Z z ∧ ∃ t : ℝ, ∀ x ∈ Ioo (t-asPay A Z z/2) (t+asPay A Z z/2), A.Inn x Y := by
  unfold asPay
  split_ifs with l k
  · refine ⟨zero_le_one,chord u zero_lt_one (by simpa using u.c_le) ?_ ?_⟩
    · rw [e]
      exact wall_long u lo l
    rw [e,abs_lt]
    unfold D
    constructor <;> linarith [u.h_lo,(cut'_bounds A).2,rtRange.1,rtRange.2]
  · exact ⟨clip_nonneg _ _,clip_chord u (lt_of_not_ge l) k r e⟩
  · exact ⟨le_rfl,0,fun x h => by exfalso;linarith [h.1,h.2]⟩

variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ}

def longIval (t w : ℝ) := Ioo (t-w/2) (t+w/2)

theorem Family.capacity (f : Family W Z S) (w0 : 0 ≤ W) {Y : ℝ} (r : Z ≤ 4-Real.sqrt 2)
    (z : ι → ℝ) (h : ∀ i, (S i).h ≤ z i) (e : ∀ i, |Y-(S i).y|=|D-z i|) :
    ∑ i, asPay (S i) Z (z i) ≤ W := by
  let w := fun i => asPay (S i) Z (z i)
  have pos (i : ι) : 0 ≤ w i := (generalEstimate (f.unit i) r (h i) (e i)).1
  choose t hc using fun i => (generalEstimate (f.unit i) r (h i) (e i)).2
  let I := fun i => longIval (t i) (w i)
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ι))) I := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x xi xj
    exact (f.sep i j ne).out (f.unit i) (f.unit j) (hc i x xi).has (hc j x xj)
  have eq : volume.real (⋃ i ∈ (Finset.univ : Finset (ι)), I i) = ∑ i, w i := by
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
      (fun i _ => by unfold I longIval; rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold I longIval
    rw [Real.volume_real_Ioo_of_le (by linarith [pos i])]
    ring
  have sub : (⋃ i ∈ (Finset.univ : Finset (ι)), I i) ⊆ Icc 0 (W) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hx
    have m := (hc i x hi).has
    have a1 := m.bound (f.unit i) (-1) (-0)
    have a2 := m.bound (f.unit i) 1 0
    rw [Sq.w_neg,(f.unit i).w1] at a1
    rw [(f.unit i).w1] at a2
    exact ⟨by linarith only [a1,(f.inside i).1],by linarith only [a2,(f.inside i).2.1]⟩
  have u := measureReal_mono (μ:=volume) sub (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
  rw [eq,Real.volume_real_Icc_of_le w0,sub_zero] at u
  exact u

end Domino
