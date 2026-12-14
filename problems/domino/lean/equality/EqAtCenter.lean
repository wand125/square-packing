import EqJoin

noncomputable section
namespace Domino.Equal
open Tn5
variable {ι : Type} [Fintype ι] {S : ι → Sq} {Z W : ℝ} {m : ℕ}

def upperFlank (S : ι → Sq) (Z : ℝ) (j : ι) : Prop :=
  (∃ i, Z-cut ≤ (S i).y ∧ Along (S i) (S j) 1 (-1)) ∧
  (∃ k, Z-cut ≤ (S k).y ∧ Along (S j) (S k) 1 1)

private theorem up_along {A B : Sq} {t : ℝ}
    (h : Along (upAt Z A) (upAt Z B) 1 t) : Along A B 1 (-t) := by
  have eq (P : Sq) : (upAt Z P).w 1 t = P.w 1 (-t) := by
    simp only [upAt,Sq.w,mul_one]
    rw [show P.c+ -P.s*t=P.c+P.s*(-t) by ring,
      show P.c*t- -P.s= -(P.c*(-t)-P.s) by ring,abs_neg]
  unfold Along at *
  rw [eq,eq] at h
  simp only [upAt] at h
  linarith only [h]

theorem equal_center (f : Family W Z S) (n : Fintype.card ι = 2*m+1)
    (hz : 1+Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (width : W = (m:ℝ)+gap Z) :
    ∃ j, (∀ i, (S i).y = Z/2 → i=j) ∧
      (S j).y=Z/2 ∧ (S j).c=Real.sqrt 2/2 ∧ |(S j).s|=Real.sqrt 2/2 ∧
      (∃ k : ℕ, 1 ≤ k ∧ k<m ∧ (S j).x=k+gap Z/2) ∧ flank S j ∧ upperFlank S Z j := by
  obtain ⟨lo,hi,one⟩ := equal_counts f n hz zH (by unfold gap at width;linarith)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp one
  have jmem : j ∈ middleSet S cut (Z-cut) := by rw [hj]; exact Finset.mem_singleton_self j
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp jmem).2
  have same : lowerSet (fun i => upAt Z (S i)) cut = upperSet S (Z-cut) := by
    ext i
    simp only [lowerSet,upperSet,Finset.mem_filter,Finset.mem_univ,true_and,upAt]
    constructor <;> intro <;> linarith
  have fl := tight_bottom f hz zH width lo j a
  have us := tight_bottom (upAt_frame f) hz zH width (by rw [same,hi]) j
    (by change cut < Z-(S j).y; linarith)
  have cy : (S j).y = Z/2 := by
    rcases le_total (S j).y (Z/2) with l|l
    · exact (fl l).1
    have e := (us (by change Z-(S j).y ≤ Z/2; linarith)).1
    change Z-(S j).y = Z/2 at e
    linarith
  obtain ⟨_,ec,es,ex,lf⟩ := fl cy.le
  obtain ⟨⟨i,ih,il⟩,⟨k,kh,kl⟩⟩ := (us (by change Z-(S j).y ≤ Z/2; linarith)).2.2.2.2
  refine ⟨j,?_,cy,ec,es,ex,lf,⟨i,?_,up_along il⟩,⟨k,?_,?_⟩⟩
  · intro q eq
    have h : q ∈ middleSet S cut (Z-cut) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q,by rw [eq,←cy]; exact ⟨a,b⟩⟩
    rw [hj] at h
    exact Finset.mem_singleton.mp h
  · change Z-(S i).y ≤ cut at ih
    linarith
  · change Z-(S k).y ≤ cut at kh
    linarith
  simpa only [neg_neg] using up_along kl
end Domino.Equal
