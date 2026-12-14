import DomLongSlope

/-! A finite prefix of the bottom row pays for its cardinality, plus the
potential of the last separator. No global choice of axes is required. -/
noncomputable section
namespace Domino
open Tn5
variable {ι : Type} {S : ι → Sq} {W Z : ℝ}

theorem Family.reverse_frame (f : Family W Z S) :
    Family W Z (fun i => (S i).mirror W) := by
  refine ⟨fun i => by simpa only [Sq.Unit,Sq.mirror,neg_sq,abs_neg] using f.unit i,?_,fun i j n => (f.sep i j n).mirror W⟩
  intro i
  rw [show ((S i).mirror W).h = (S i).h by simp only [Sq.h,Sq.mirror,abs_neg]]
  obtain ⟨l,r,b,t⟩ := f.inside i
  simp only [Sq.mirror]
  exact ⟨by linarith,by linarith,b,t⟩

theorem Family.to_sector (f : Family W Z S) (hz : 1+Real.sqrt 2 ≤ Z)
    (zH : Z ≤ 5*Real.sqrt 2/2-1) (row : RowPotential) (L : Finset ι)
    (j : ι) (hj : (S j).y ≤ Z/2) (outside : j ∉ L)
    (prefix_ok : ∀ i ∈ L, (S i).y ≤ cut ∧ (S i).x ≤ (S j).x) :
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
    have ey' : (S i).y ≤ Z/2 := by linarith only [ey,cut_range.2,hz,rtRange.1]
    have earlier : ∀ k ∈ L.erase i, (S k).y ≤ cut ∧ (S k).x ≤ (S i).x := by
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
