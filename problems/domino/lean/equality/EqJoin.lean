import EqSeparator
import EqCount

noncomputable section
namespace Domino.Equal
open Tn5

variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ} {m : ℕ}

theorem tight_bottom (f : Family W Z S) (hz : 1+Real.sqrt 2 < Z)
    (zH : Z ≤ 5*Real.sqrt 2/2-1) (width : W = (m:ℝ)+gap Z)
    (lo : (lowerSet S cut).card=m) (j : ι) (bot : cut < (S j).y)
    (can : (S j).y ≤ Z/2) :
    (S j).y = Z/2 ∧ (S j).c = Real.sqrt 2/2 ∧ |(S j).s| = Real.sqrt 2/2 ∧
    (∃ k : ℕ, 1 ≤ k ∧ k < m ∧ (S j).x = k + gap Z/2) ∧ flank S j := by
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
  obtain ⟨u,left,al⟩ := last_separator f hz.le zH row L j can
    (fun h => notin (Finset.mem_filter.mp h).1)
    (fun _ h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2,
      (Finset.mem_filter.mp h).2⟩)
  have rev := f.reverse_frame
  have rp : ∀ i ∈ R, (S i).y ≤ cut ∧ W-(S i).x ≤ W-(S j).x := by
    intro i hi
    obtain ⟨q,n⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_filter.mp q).2,sub_le_sub_left (lt_of_not_ge n).le _⟩
  obtain ⟨v,right,ar⟩ := last_separator rev hz.le zH row R j can
    (fun h => notin (Finset.mem_filter.mp h).1) rp
  have widthR : ((S j).mirror W).w 1 v = (S j).w 1 (-v) := by
    rw [Sq.mirror_w,← Sq.w_neg (S j) 1 (-v),neg_neg]
  rw [widthR] at right
  simp only [Sq.mirror] at right

  have lf : (L.card:ℝ) + charge (S j) u u ≤ (S j).x := by
    unfold charge;linarith only [left]
  have rf : (R.card:ℝ) + charge (S j) v (-v) ≤ W-(S j).x := by
    unfold charge;linarith only [right]
  have reached' : reached (S j) Z u v := by
    unfold reached
    linarith only [lf,rf,count,width]
  obtain ⟨ey,ec,es⟩ := exact_position hz zH (f.unit j) bot.le can reached'
  obtain ⟨eu,ev,cl,cr⟩ := exact_slopes hz zH (f.unit j) bot.le can reached'
  have xc : (S j).x = L.card+gap Z/2 := by linarith only [lf,rf,count,width,cl,cr]
  rw [eu] at al
  rw [ev] at ar
  obtain ⟨i,hi,hli⟩ := al.resolve_left (by norm_num)
  obtain ⟨k,hk,hrk⟩ := ar.resolve_left (by norm_num)
  have hL := Finset.card_pos.mpr (show L.Nonempty from ⟨i,hi⟩)
  have hR := Finset.card_pos.mpr (show R.Nonempty from ⟨k,hk⟩)
  refine ⟨ey,ec,es,⟨L.card,hL,by omega,xc⟩,?_,?_⟩
  · exact ⟨i,(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,hli⟩
  exact ⟨k,(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2,unmirror hrk⟩
end Domino.Equal
