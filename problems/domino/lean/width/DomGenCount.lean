import DomNoPair
import DomTwin
import DomGenSection
import DomAllocation

noncomputable section
namespace Domino
open Tn5 Finset
variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ} {m : ℕ}

theorem both_le (twin : TwinBound) {A : Sq} (u : A.Unit)
    (hz : 1+Real.sqrt 2 ≤ Z) (zH : Z ≤ 4-Real.sqrt 2) (y : ℝ) :
    1 + (if cut' A < y ∧ y < Z-cut' A then 6*Real.sqrt 2-3-2*Z else 0)
        ≤ asPay A Z y + asPay A Z (Z-y) := by
  have h := cut'_gap A hz
  unfold asPay
  by_cases lo : cut' A < y
  · by_cases hi : y < Z-cut' A
    · rw [if_pos ⟨lo,hi⟩,if_neg lo.not_ge,if_pos hi,
        if_neg (show ¬Z-y ≤ cut' A by linarith),if_pos (show Z-y < Z-cut' A by linarith)]
      linarith only [twin u lo hi zH]
    rw [if_neg (fun a => hi a.2),if_neg lo.not_ge,if_neg hi,
      if_pos (show Z-y ≤ cut' A by linarith)]
    linarith
  rw [if_neg (fun a => lo a.1),if_pos (le_of_not_gt lo),
    if_neg (show ¬Z-y ≤ cut' A by linarith),if_neg (show ¬Z-y < Z-cut' A by linarith)]

private theorem wall (A : Sq) (Z y : ℝ) :
    (if y ≤ cut' A then 1 else 0) ≤ asPay A Z y := by
  unfold asPay
  split_ifs <;> first | exact le_rfl | exact clip_nonneg _ _

theorem Family.counts (f : Family W Z S) (twin : TwinBound) (n : Fintype.card ι = 2*m+1)
    (hz : 1+Real.sqrt 2 ≤ Z) (zH : Z ≤ 4-Real.sqrt 2)
    (narrow : W < (m : ℝ) + 2 + Real.sqrt 2 - Z) :
    (nearFloor S).card=m ∧ (nearCeil S Z).card=m ∧
    (betweenRows S Z).card=1 := by
  have w0 : 0 ≤ W := by
    have ne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i⟩ := ne
    linarith [(f.unit i).h_lo,(f.inside i).1,(f.inside i).2.1]
  have lo := f.capacity w0 (Y:=D) zH (fun i => (S i).y)
    (fun i => (f.inside i).2.2.1) (fun _ => rfl)
  have hi := f.capacity w0 (Y:=Z-D) zH (fun i => Z-(S i).y)
    (fun i => by linarith [(f.inside i).2.2.2])
    (fun i => by rw [show Z-D-(S i).y = -(D-(Z-(S i).y)) by ring,abs_neg])
  have lc : (nearFloor S).card ≤ m := by
    have e := (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => wall (S i) Z (S i).y)).trans lo
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
    change ((nearFloor S).card:ℝ) ≤ W at e
    have q : ((nearFloor S).card:ℝ) < m+1 := by linarith
    have q' : (nearFloor S).card < m+1 := by exact_mod_cast q
    omega
  have hc : (nearCeil S Z).card ≤ m := by
    have e := (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => wall (S i) Z (Z-(S i).y))).trans hi
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
    have eq : (Finset.univ.filter fun i => Z-(S i).y ≤ cut' (S i)) = nearCeil S Z := by
      ext i
      simp only [nearCeil,mem_filter,mem_univ,true_and]
      constructor <;> intro <;> linarith
    rw [eq] at e
    have q : ((nearCeil S Z).card:ℝ) < m+1 := by linarith
    have q' : (nearCeil S Z).card < m+1 := by exact_mod_cast q
    omega
  have count : (nearFloor S).card + (nearCeil S Z).card + (betweenRows S Z).card = 2*m+1 := by
    have z := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) (ι:=ι) rfl
      (fun i _ => show (if (S i).y ≤ cut' (S i) then 1 else 0) + (if Z-cut' (S i) ≤ (S i).y then 1 else 0) +
        (if cut' (S i) < (S i).y ∧ (S i).y < Z-cut' (S i) then 1 else 0) = (1:ℕ) by
          have hh := cut'_gap (S i) hz
          split_ifs <;> first | norm_num; done | grind)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at z
    simpa only [nearFloor,nearCeil,betweenRows,sum_const,smul_eq_mul,mul_one,card_univ,n] using z
  have mc : (betweenRows S Z).card ≤ 2 := by
    have e := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => both_le twin (f.unit i) hz zH (S i).y)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,n] at e
    push_cast at e
    by_contra! bad
    have r : (3:ℝ) ≤ (betweenRows S Z).card := by exact_mod_cast (show 3 ≤ (betweenRows S Z).card by omega)
    have k := mul_le_mul_of_nonneg_right r (show 0 ≤ 6*Real.sqrt 2-3-2*Z by linarith [rtRange.1])
    unfold betweenRows at k
    linarith only [e,k,lo,hi,narrow,zH,rtRange.1]
  have ne : (betweenRows S Z).card ≠ 2 := by
    intro two
    rw [two] at count
    exact no_pair f twin (@twin_small) (@steep_clip) zH narrow.le lo hi count two
  omega
end Domino
