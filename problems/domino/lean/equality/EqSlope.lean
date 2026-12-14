import EqSquare

noncomputable section
namespace Domino.Equal
open Tn5
variable {Z : ℝ} {A : Sq} {u v : ℝ}

private theorem diamond_support (s : |A.s| = A.c) (v : ℝ) :
    A.c ≤ A.w 1 v ∧ A.c*v ≤ A.w 1 v ∧ A.c*(-v) ≤ A.w 1 v := by
  have p := le_abs_self (A.c+A.s*v)
  have q := neg_le_abs (A.c+A.s*v)
  have r := le_abs_self (A.c*v-A.s)
  have t := neg_le_abs (A.c*v-A.s)
  simp only [Sq.w,mul_one]
  rcases le_total 0 A.s with h|h
  · rw [abs_of_nonneg h] at s
    rw [s] at p q r t ⊢
    refine ⟨?_,?_,?_⟩ <;> linarith only [p,q,r,t]
  rw [abs_of_nonpos h] at s
  have e : A.s = -A.c := by linarith
  rw [e] at p q r t ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith only [p,q,r,t]

private theorem unique_side (a : 0 < A.y-1) (b : A.y-1 < A.c)
    (w : A.c ≤ A.w 1 v) (t : A.c*u ≤ A.w 1 v) :
    A.c-(A.y-1) ≤ A.w 1 v-u*(A.y-1) ∧
      (A.w 1 v-u*(A.y-1) ≤ A.c-(A.y-1) → u=1) := by
  rcases lt_trichotomy u 1 with l|l|l
  · have h := mul_pos (sub_pos.mpr l) a
    exact ⟨by linarith,fun hh => by linarith⟩
  · rw [l]
    exact ⟨by linarith,fun _ => rfl⟩
  have h := mul_pos (sub_pos.mpr l) (sub_pos.mpr b)
  exact ⟨by linarith,fun hh => by linarith⟩

theorem exact_slopes (hz : 1 + Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (ha : A.Unit) (z : cut ≤ A.y) (y : A.y ≤ Z/2)
    (r : reached A Z u v) :
    u=1 ∧ v=1 ∧ charge A u u = gap Z/2 ∧ charge A v (-v) = gap Z/2 := by
  obtain ⟨hy,hc,hs⟩ := exact_position hz zH ha z y r
  have q := diamond_support (A:=A) (hs.trans hc.symm)
  have a : 0 < A.y-1 := by linarith [rtRange.1]
  have b : A.y-1 < A.c := by linarith [rtRange.2]
  obtain ⟨l,le⟩ := unique_side a b (q u).1 (q u).2.1
  obtain ⟨k,ke⟩ := unique_side a b (q (-v)).1
    (show A.c*v ≤ A.w 1 (-v) by simpa only [neg_neg] using (q (-v)).2.2)
  have f := free_charge r (slopes_le zH ha z y r)
  have e : gap Z / 2 = A.c-(A.y-1) := by unfold gap;linarith
  have eu := le (by linarith)
  have ev := ke (by linarith)
  have zero : Fpot 1 = 0 := by norm_num [Fpot]
  unfold reached charge at r
  subst u v
  rw [zero] at r
  refine ⟨rfl,rfl,?_,?_⟩ <;> unfold charge <;> rw [zero] <;> linarith
end Domino.Equal
