import EqSlope

noncomputable section
namespace Domino.Equal
open Tn5
variable {ι : Type} {S : ι → Sq} {W Z : ℝ}

theorem unmirror {A B : Sq} (h : Along (A.mirror W) (B.mirror W) 1 1) :
    Along B A 1 (-1) := by
  unfold Along at *
  rw [Sq.mirror_w,Sq.mirror_w] at h
  rw [← Sq.w_neg A 1 (-1),← Sq.w_neg B 1 (-1),neg_neg]
  simp only [Sq.mirror] at *
  linarith

def flank (S : ι → Sq) (j : ι) : Prop :=
  (∃ i, (S i).y ≤ cut ∧ Along (S i) (S j) 1 1) ∧
  (∃ k, (S k).y ≤ cut ∧ Along (S j) (S k) 1 (-1))

theorem last_separator (f : Family W Z S) (hz : 1+Real.sqrt 2 ≤ Z)
    (zH : Z ≤ 5*Real.sqrt 2/2-1) (row : RowPotential) (L : Finset ι)
    (j : ι) (hj : (S j).y ≤ Z/2) (outside : j ∉ L)
    (prefix_ok : ∀ i ∈ L, (S i).y ≤ cut ∧ (S i).x ≤ (S j).x) :
    ∃ t : ℝ, (L.card : ℝ) + (S j).w 1 t - t*((S j).y - 1) + Fpot t ≤ (S j).x ∧
      (t=0 ∨ ∃ i ∈ L, Along (S i) (S j) 1 t) := by
  classical
  rcases L.eq_empty_or_nonempty with hempty|hne
  · refine ⟨0,?_,Or.inl rfl⟩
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
  obtain ⟨s,hs⟩ := f.to_sector hz zH row (L.erase i) i ey'
    (Finset.notMem_erase _ _) earlier
  have gap := gap_strip zH ((f.unit i).h_lo.trans (f.inside i).2.2.1) ey'
    ((f.unit j).h_lo.trans (f.inside j).2.2.1) hj
  obtain ⟨t,st⟩ := slope (f.unit i) (f.unit j) (f.sep i j ne) gap ex
  have budget := row (f.unit i) (f.inside i).2.2.1 ey s t
  have count : ((L.erase i).card : ℝ) + 1 = (L.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hi
  refine ⟨t,?_,Or.inr ⟨i,hi,st⟩⟩
  unfold Along at st
  linarith only [budget,hs,st,count]

end Domino.Equal
