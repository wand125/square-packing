import EqSector
import EqRow

/-! Equality along both sides of the lower row. -/
noncomputable section
namespace Domino.Equal
open Tn5
variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ} {m k : ℕ}

theorem divide (f : Family W Z S) (hz : 1+Real.sqrt 2 < Z)
    (zH : Z ≤ 5*Real.sqrt 2/2-1) (width : W = (m:ℝ)+gap Z)
    (lo : (lowerSet S cut).card=m) (hi : (upperSet S (Z-cut)).card=m)
    (j : ι) (can : (S j).y = Z/2) (x : (S j).x=k+gap Z/2) :
    ∃ L R : Finset ι, L.card=k ∧ L.card+R.card=m ∧
      (∀ i ∈ L, (S i).y ≤ cut) ∧ (∀ i ∈ R, (S i).y ≤ cut) ∧
      Segment S L 1 ∧ Segment (fun i => (S i).mirror W) R 1 := by
  have criterion : RowCriterion := @Equality.row_exact
  have noY := no_threshold f hz zH width hi j can
  have noM (i : ι) (b : ((S i).mirror W).y = cut) : |((S i).mirror W).s| ≠ ((S i).mirror W).c := by
    simp only [Sq.mirror, abs_neg]
    exact noY i b
  have bot : cut < (S j).y := by linarith [cut_range.2,rtRange.1]
  classical
  let I := lowerSet S cut
  let E := fun i => (S i).x ≤ (S j).x
  let L := I.filter E
  let R := I.filter fun i => ¬E i
  have notin : j ∉ I := by
    intro e
    exact bot.not_ge (Finset.mem_filter.mp e).2
  have sm : L.card + R.card = m :=
    (Finset.card_filter_add_card_filter_not (s:=I) E).trans lo
  have count : (L.card:ℝ) + R.card = m := by exact_mod_cast sm
  obtain ⟨u,left,al,_⟩ := sector f hz.le zH criterion noY L j can.le
    (fun h => notin (Finset.mem_filter.mp h).1)
    (fun _ h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2,
      (Finset.mem_filter.mp h).2⟩)
  have rev := f.reverse_frame
  have rp : ∀ i ∈ R, (S i).y ≤ cut ∧ W-(S i).x ≤ W-(S j).x := by
    intro i hi
    obtain ⟨q,n⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_filter.mp q).2,sub_le_sub_left (lt_of_not_ge n).le _⟩
  obtain ⟨v,right,ar,_⟩ := sector rev hz.le zH criterion noM R j can.le
    (fun h => notin (Finset.mem_filter.mp h).1) rp
  have widthR : ((S j).mirror W).w 1 v = (S j).w 1 (-v) := by
    rw [Sq.mirror_w,← Sq.w_neg (S j) 1 (-v),neg_neg]
  rw [widthR] at right ar
  simp only [Sq.mirror] at right ar

  have lf : (L.card:ℝ) + charge (S j) u u ≤ (S j).x := by
    unfold charge;linarith only [left]
  have rf : (R.card:ℝ) + charge (S j) v (-v) ≤ W-(S j).x := by
    unfold charge;linarith only [right]
  have reached' : reached (S j) Z u v := by
    unfold reached
    linarith only [lf,rf,count,width]
  obtain ⟨eu,ev,cl,cr⟩ := exact_slopes hz zH (f.unit j) bot.le can.le reached'
  have xc : (S j).x = L.card+gap Z/2 := by linarith only [lf,rf,count,width,cl,cr]

  have ec : (L.card:ℝ) = k := by linarith only [x,xc]
  refine ⟨L,R,by exact_mod_cast ec,sm,?_,?_,?_,?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  · intro i hi
    exact (rp i hi).1
  · rw [←eu]
    apply al
    unfold charge at cl
    linarith only [cl,xc]
  rw [←ev]
  apply ar
  unfold charge at cr
  linarith only [cr,xc,count,width]

end Domino.Equal
