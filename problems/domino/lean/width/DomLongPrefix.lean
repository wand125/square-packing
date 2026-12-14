import DomLongSlope
import DomAllocation

/-! A finite prefix of the bottom row pays for its cardinality, plus the
potential of the last separator. No global choice of axes is required. -/
noncomputable section
namespace Domino
open Tn5
variable {ι : Type} {S : ι → Sq} {W Z : ℝ}

def RowWide : Prop :=
  ∀ {A : Sq}, A.Unit → A.h ≤ A.y → A.y ≤ cut' A →
    ∀ v u : ℝ, 1 + Fpot u - Fpot v ≤ A.w 1 v + A.w 1 u + (u-v)*(A.y-1)

theorem cut'_mirror (A : Sq) (W : ℝ) : cut' (A.mirror W) = cut' A := by
  simp only [cut',Sq.mirror,abs_neg]

theorem cut'_up (A : Sq) (Z : ℝ) : cut' (upAt Z A) = cut' A := by
  simp only [cut',upAt,abs_neg]

theorem Family.reverse_frame (f : Family W Z S) :
    Family W Z (fun i => (S i).mirror W) := by
  refine ⟨fun i => by simpa only [Sq.Unit,Sq.mirror,neg_sq,abs_neg] using f.unit i,?_,fun i j n => (f.sep i j n).mirror W⟩
  intro i
  rw [show ((S i).mirror W).h = (S i).h by simp only [Sq.h,Sq.mirror,abs_neg]]
  obtain ⟨l,r,b,t⟩ := f.inside i
  simp only [Sq.mirror]
  exact ⟨by linarith,by linarith,b,t⟩

theorem Family.to_sector (f : Family W Z S) (hz : 1+Real.sqrt 2 ≤ Z)
    (zH : Z ≤ 4-Real.sqrt 2) (row : RowWide) (L : Finset ι)
    (j : ι) (hj : (S j).y ≤ Z/2) (outside : j ∉ L)
    (prefix_ok : ∀ i ∈ L, (S i).y ≤ cut' (S i) ∧ (S i).x ≤ (S j).x) :
    ∃ t : ℝ, (L.card : ℝ) + (S j).w 1 t - t*((S j).y - 1) + Fpot t ≤ (S j).x := by
  classical
  induction L using Finset.strongInductionOn generalizing j with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with hempty|hne
    · refine ⟨0,?_⟩
      rw [hempty,Finset.card_empty,Nat.cast_zero,(f.unit j).w1,Fpot_zero]
      linarith only [(f.inside j).1]
    obtain ⟨i,hi,far⟩ := L.exists_max_image (fun z => (S z).x) hne
    have ne : i ≠ j := by rintro rfl; exact outside hi
    obtain ⟨ey,ex⟩ := prefix_ok i hi
    have ey' : (S i).y ≤ Z/2 := by linarith only [ey,cut'_gap (S i) hz]
    have earlier : ∀ k ∈ L.erase i, (S k).y ≤ cut' (S k) ∧ (S k).x ≤ (S i).x := by
      intro k hk
      have kin := (Finset.mem_erase.mp hk).2
      exact ⟨(prefix_ok k kin).1,far k kin⟩
    obtain ⟨s,hs⟩ := ih (L.erase i) (Finset.erase_ssubset hi) i ey'
      (Finset.notMem_erase _ _) earlier
    have gap := gap_strip zH ((f.unit i).h_lo.trans (f.inside i).2.2.1) ey'
      ((f.unit j).h_lo.trans (f.inside j).2.2.1) hj
    obtain ⟨t,st⟩ := slope (f.unit i) (f.unit j) (f.sep i j ne) gap ex
    have budget := row (f.unit i) (f.inside i).2.2.1 ey s t
    have count : ((L.erase i).card : ℝ) + 1 = (L.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hi
    use t
    unfold Along at st
    linarith only [budget,hs,st,count]

end Domino
