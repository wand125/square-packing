import DomAll

noncomputable section
namespace Domino.Equal
open Tn5 Finset
variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ} {m : ℕ}

private theorem both_eq (hz : 1+Real.sqrt 2 < Z) (y : ℝ) :
    1 + (if cut < y ∧ y < Z-cut then 6*Real.sqrt 2-3-2*Z else 0)
        = asPay Z y + asPay Z (Z-y) := by
  have h : cut < Z-cut := by linarith [cut_range.2,rtRange.1]
  unfold asPay D
  split_ifs <;> first | linarith | grind

private theorem wall (zH : Z ≤ 5*Real.sqrt 2/2-1) (y : ℝ) :
    (if y ≤ cut then 1 else 0) ≤ asPay Z y := by
  unfold asPay
  split_ifs with a b <;> first | exact le_rfl |
    (unfold cut D at *; linarith [rtRange.1])

theorem equal_counts (f : Family W Z S) (n : Fintype.card ι = 2*m+1)
    (hz : 1+Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (narrow : W ≤ (m : ℝ) + 2 + Real.sqrt 2 - Z) :
    (lowerSet S cut).card=m ∧ (upperSet S (Z-cut)).card=m ∧
    (middleSet S cut (Z-cut)).card=1 := by
  have w0 : 0 ≤ W := by
    have ne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i⟩ := ne
    linarith [(f.unit i).h_lo,(f.inside i).1,(f.inside i).2.1]
  have lo := f.capacity w0 (Y:=D) zH (fun i => (S i).y)
    (fun i => (f.inside i).2.2.1) (fun _ => rfl)
  have hi := f.capacity w0 (Y:=Z-D) zH (fun i => Z-(S i).y)
    (fun i => by linarith [(f.inside i).2.2.2])
    (fun i => by rw [show Z-D-(S i).y = -(D-(Z-(S i).y)) by ring,abs_neg])
  have lc : (lowerSet S cut).card ≤ m := by
    have e := (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => wall zH (S i).y)).trans lo
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
    change ((lowerSet S cut).card:ℝ) ≤ W at e
    have q : ((lowerSet S cut).card:ℝ) < m+1 := by linarith
    have q' : (lowerSet S cut).card < m+1 := by exact_mod_cast q
    omega
  have hc : (upperSet S (Z-cut)).card ≤ m := by
    have e := (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => wall zH (Z-(S i).y))).trans hi
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
    have eq : (Finset.univ.filter fun i => Z-(S i).y ≤ cut) = upperSet S (Z-cut) := by
      ext i
      simp only [upperSet,mem_filter,mem_univ,true_and]
      constructor <;> intro <;> linarith
    rw [eq] at e
    have q : ((upperSet S (Z-cut)).card:ℝ) < m+1 := by linarith
    have q' : (upperSet S (Z-cut)).card < m+1 := by exact_mod_cast q
    omega
  have mc : (middleSet S cut (Z-cut)).card ≤ 1 := by
    have e := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) (ι:=ι) rfl
      (fun i _ => both_eq hz (S i).y)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,n] at e
    push_cast at e
    by_contra! bad
    have r : (2:ℝ) ≤ (middleSet S cut (Z-cut)).card := by exact_mod_cast (show 2 ≤ (middleSet S cut (Z-cut)).card by omega)
    have k := mul_le_mul_of_nonneg_right r (show 0 ≤ 6*Real.sqrt 2-3-2*Z by linarith [rtRange.1])
    unfold middleSet at k
    linarith only [e,k,lo,hi,narrow,zH,rtRange.1]
  have count : (lowerSet S cut).card + (upperSet S (Z-cut)).card + (middleSet S cut (Z-cut)).card = 2*m+1 := by
    have h : cut < Z-cut := by linarith [cut_range.2,rtRange.1]
    have z := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) (ι:=ι) rfl
      (fun i _ => show (if (S i).y ≤ cut then 1 else 0) + (if Z-cut ≤ (S i).y then 1 else 0) +
        (if cut < (S i).y ∧ (S i).y < Z-cut then 1 else 0) = (1:ℕ) by
          split_ifs <;> first | norm_num; done | grind)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at z
    simpa only [lowerSet,upperSet,middleSet,sum_const,smul_eq_mul,mul_one,card_univ,n] using z
  omega
end Domino.Equal
