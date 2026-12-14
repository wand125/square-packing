import PotLow
import PotHigh

noncomputable section
namespace Domino
open Tn5
namespace Row

private theorem axis_toll {y : ℝ} (hy : 1/2 ≤ y) (ht : y ≤ cut) (t : ℝ) :
    Fpot t ≤ |t|/2+t*(y-1) ∧ -Fpot t ≤ |t|/2-t*(y-1) := by
  have e := cut_range.2
  rcases le_or_gt 0 t with h|h
  · rw [abs_of_nonneg h]
    constructor
    · linarith only [Fp_le h,mul_nonneg h (sub_nonneg.mpr hy)]
    have k := mul_nonneg h (show 0 ≤ 1.122-y by linarith)
    rcases le_or_gt t (12/5) with a|a
    · rw [Fp h a]
      linarith only [h,k]
    rw [Ft a]
    linarith only [a,k,Cpot_range.2]
  have b := Fn (m:=-t) (by linarith)
  rw [neg_neg] at b
  rw [b,abs_of_neg h]
  constructor
  · have k := mul_nonpos_of_nonpos_of_nonneg h.le (show 0 ≤ 1.122-y by linarith)
    linarith only [Bfirst (-t),k,h]
  linarith only [Bnonneg (show 0 ≤ -t by linarith),mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hy)]

theorem upright {A : Sq} (ha : A.Unit) (hs : A.s = 0) (hy : A.h ≤ A.y) (ht : A.y ≤ cut)
    (v u : ℝ) : 1+Fpot u-Fpot v ≤ A.w 1 v+A.w 1 u+(u-v)*(A.y-1) := by
  have a := axis_toll (ha.h_lo.trans hy) ht
  have k : A.c = 1 := by nlinarith [ha.c_nonneg,ha.1]
  simp only [Sq.w,hs,k,zero_mul,add_zero,one_mul,sub_zero,abs_one]
  linarith only [(a u).1,(a v).2]

end Row

/-- A whole row is bounded by summing these inequalities for its successive
    supporting lines X + t (Y - 1) = const.  The two interior terms cancel. -/
theorem row : RowPotential := by
  intro A ha hy ht v u
  by_cases hs : A.s = 0
  · exact Row.upright ha hs hy ht v u
  rcases le_total u v with h|h
  · have a := Row.high_row ha hs h
    unfold Row.δ at a
    linarith only [a,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)]
  linarith only [Row.low_row ha hs h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]

end Domino
