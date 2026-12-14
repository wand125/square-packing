import DomLongPrefix
import DomGenCore

/-! The lower row and the middle square force the
full width. If the middle is above the midline, reflect vertically first. -/
noncomputable section
namespace Domino
open Tn5

variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ} {m : ℕ}

theorem Family.bottom_core (f : Family W Z S) (hz : 1+Real.sqrt 2 ≤ Z)
    (zH : Z ≤ 4-Real.sqrt 2) (row : RowWide)
    (lo : (nearFloor S).card=m) (j : ι) (bot : cut' (S j) < (S j).y)
    (can : (S j).y ≤ Z/2) : (m:ℝ) + 2 + Real.sqrt 2 - Z ≤ W := by
  classical
  let I := nearFloor S
  let E := fun i => (S i).x ≤ (S j).x
  let L := I.filter E
  let R := I.filter fun i => ¬E i
  have notin : j ∉ I := by
    intro e
    exact bot.not_ge (Finset.mem_filter.mp e).2
  have count : (L.card:ℝ) + R.card = m := by
    have sm : L.card + R.card = m :=
      (Finset.card_filter_add_card_filter_not (s:=I) E).trans lo
    exact_mod_cast sm
  obtain ⟨u,left⟩ := f.to_sector hz zH row L j can
    (fun h => notin (Finset.mem_filter.mp h).1)
    (fun _ h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2,
      (Finset.mem_filter.mp h).2⟩)
  have rev := f.reverse_frame
  have rp : ∀ i ∈ R, (S i).y ≤ cut' (S i) ∧ W-(S i).x ≤ W-(S j).x := by
    intro i hi
    obtain ⟨q,n⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_filter.mp q).2,sub_le_sub_left (lt_of_not_ge n).le _⟩
  obtain ⟨v,right⟩ := rev.to_sector hz zH row R j can
    (fun h => notin (Finset.mem_filter.mp h).1) (fun i h => by
      rw [cut'_mirror]; exact rp i h)
  have width : ((S j).mirror W).w 1 v = (S j).w 1 (-v) := by
    rw [Sq.mirror_w,← Sq.w_neg (S j) 1 (-v),neg_neg]
  rw [width] at right
  simp only [Sq.mirror] at right
  linarith only [left,right,core_width hz zH (f.unit j) ((cut'_bounds _).1.trans bot.le) can u v,count]

theorem Family.block (f : Family W Z S) (hz : 1+Real.sqrt 2 ≤ Z)
    (zH : Z ≤ 4-Real.sqrt 2) (row : RowWide)
    (lo : (nearFloor S).card=m) (hi : (nearCeil S Z).card=m)
    (one : (betweenRows S Z).card=1) : (m:ℝ) + 2 + Real.sqrt 2 - Z ≤ W := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (betweenRows S Z).card by omega)
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp hj).2
  rcases le_total (S j).y (Z/2) with p|p
  · exact f.bottom_core hz zH row lo j a p
  have same : nearFloor (fun i => upAt Z (S i)) = nearCeil S Z := by
    ext i
    simp only [nearFloor,nearCeil,Finset.mem_filter,Finset.mem_univ,true_and,cut'_up]
    change Z-(S i).y ≤ cut' (S i) ↔ Z-cut' (S i) ≤ (S i).y
    constructor <;> intro <;> linarith
  refine (upAt_frame f).bottom_core hz zH row (by rw [same,hi]) j ?_ ?_
  · rw [cut'_up]
    change cut' (S j) < Z-(S j).y
    linarith
  · change Z-(S j).y ≤ Z/2
    linarith

end Domino
