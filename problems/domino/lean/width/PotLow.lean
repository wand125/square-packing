import PotLowScalar

noncomputable section
namespace Domino.Row
open Tn5

private theorem Bscale {p m : ℝ} (hm : 0 ≤ m) (h : m ≤ p) :
    m*B p ≤ p*B m := by
  have a := mul_le_mul_of_nonneg_left (Bfirst p) hm
  have b := mul_le_mul_of_nonneg_left (Bsecond p) hm
  have c := mul_le_mul_of_nonneg_left (Blast p) hm
  have d := mul_le_mul_of_nonneg_right h Cpos.le
  conv_rhs => unfold B
  simp only [min_def]
  split_ifs <;> linarith only [a,b,c,d,h]

namespace Profile
variable {f : ℝ → ℝ} {w p r q : ℝ} (P : Profile f w p r q)
include P

private theorem low_choice {m : ℝ} (hm : 0 ≤ m) :
    w ≤ f m-m*(1-w)+B m ∨ r/2-p*(1-w)+B p ≤ f m-m*(1-w)+B m := by
  rcases le_or_gt p m with h|h
  · right
    have k := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*w-1 by linarith [P.range.1])
    linarith only [P.right m,P.right_eq,k,Bmono h]
  have a := mul_le_mul_of_nonneg_left (P.left m) P.hp.le
  have b := congrArg (fun z : ℝ => m*z) P.left_eq
  have c := Bscale hm h.le
  rcases le_total w (r/2-p*(1-w)+B p) with h₁|h₁
  · left
    apply le_of_mul_le_mul_left _ P.hp
    linarith only [a,b,c,mul_le_mul_of_nonneg_left h₁ hm]
  right
  apply le_of_mul_le_mul_left _ P.hp
  linarith only [a,b,c,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h.le)]

private theorem low_opposite (u : ℝ) :
    r/2-(1-w) ≤ p*(f (-u)-u*(1-w)) := by
  rcases le_or_gt (p*u) 1 with h|h
  · have a := mul_nonneg (sub_nonneg.mpr P.qrange.1) (sub_nonneg.mpr h)
    linarith only [a,P.right_eq,mul_le_mul_of_nonneg_left (P.left (-u)) P.hp.le]
  have a := mul_nonneg (show 0 ≤ 2*w-1 by linarith [P.range.1]) (sub_nonneg.mpr h.le)
  linarith only [a,P.left_eq,mul_le_mul_of_nonneg_left (P.other (-u)) P.hp.le]

theorem low_mixed {m u : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) (hf : 1-w ≤ f (-u)-u*(1-w)) :
    1+Fpot u ≤ f m - m*(1-w)+B m + (f (-u)-u*(1-w)) := by
  rcases P.low_choice hm with h|h
  · linarith only [hf,h,Fp_le hu]
  suffices 1+Fpot u ≤ r/2-p*(1-w)+B p + (f (-u)-u*(1-w)) by linarith only [this,h]
  rcases lt_or_ge (12/5) u with t|t
  · rw [Ft t]
    apply le_of_mul_le_mul_left _ P.hp
    linarith only [P.floor_C,P.low_opposite u,mul_nonneg P.hp.le (Bnonneg P.hp.le)]
  rw [Fp hu t]
  rcases le_total (5/12) p with a|a
  · apply le_of_mul_le_mul_left _ P.hp
    linarith only [P.floor_B a,P.low_opposite u]
  have c := mul_nonneg (sub_nonneg.mpr P.qrange.1) (sub_nonneg.mpr t)
  linarith only [P.floor_cutoff a,P.left (-u),c]

end Profile

theorem low_row {A : Sq} (ha : A.Unit) (hn : A.s ≠ 0) {u v : ℝ} (h : v ≤ u) :
    1 + Fpot u - Fpot v ≤ A.w 1 v + A.w 1 u + (u-v)*(A.h-1) := by
  obtain ⟨⟨p,r,q,P⟩,⟨a,b,c,R⟩⟩ := profiles ha hn
  rcases le_or_gt 0 v with hv|hv
  · linarith only [P.pos_first u (hv.trans h),P.pos_second v hv,Fanti h]
  rcases le_or_gt u 0 with hu|hu
  · have k := R.pos_first (-v) (by linarith)
    have l := R.pos_second (-u) (by linarith)
    simp only [neg_neg] at k l
    linarith only [k,l,Fanti h]
  have e := Fn (m:=-v) (by linarith)
  rw [neg_neg] at e
  rw [e]
  have a' := R.low_mixed (m:=-v) (by linarith) hu.le (by simpa only [neg_neg] using P.pos_first u hu.le)
  simp only [neg_neg] at a'
  linarith only [a']

end Domino.Row
