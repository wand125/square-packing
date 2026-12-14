import EqRowScalar

noncomputable section
namespace Domino.Row.Profile
open Domino.Equality
variable {f : ℝ → ℝ} {w p r q : ℝ} (P : Profile f w p r q)
include P

/-- For a genuinely rotated tile the floor estimate has positive slack. -/
theorem pos_first_lt (t : ℝ) : 1-w < f t-t*(1-w) := by
  have h : r < 1+p := by nlinarith [P.hp,P.hr,P.he]
  have floor_lt : 1-w < r/2-p*(1-w) := by
    apply lt_of_mul_lt_mul_left _ P.hr.le
    linarith only [P.hw,congrArg (fun x : ℝ => x*p) P.hw,sq_pos_of_pos (sub_pos.mpr h)]
  rcases le_or_gt t p with h|h
  · linarith only [P.left t,P.left_eq,floor_lt,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr P.qrange.2)]
  linarith only [P.right t,P.right_eq,floor_lt,
    mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 2*w-1 by linarith [P.range.1])]

private theorem small_neg_lt {d : ℝ} (hd : 0 < d) (h : d ≤ p) :
    1+δ*d+B d < 2*w - q*d := by
  let R := Real.sqrt (1+d^2)
  have he : R^2 = 1+d^2 := Real.sq_sqrt (by positivity)
  have hr : 0 < R := Real.sqrt_pos.2 (by positivity)
  have e : d ≤ R := by nlinarith
  have j : r ≤ R+(p-d) := by
    nlinarith [P.he,P.hr,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h)]
  have k := mul_le_mul_of_nonneg_right j
    (show 0 ≤ 1+δ*d+B d by
      have := Bnonneg hd.le
      have : 0 ≤ δ := by linarith [δrange.1]
      positivity)
  have u := mul_le_mul_of_nonneg_left (inc_zero hd.le) (sub_nonneg.mpr h)
  apply lt_of_mul_lt_mul_left _ P.hr.le
  linarith only [k,u,A_lt hd hr he,P.hw,congrArg (fun x : ℝ => d*x) P.hq]

theorem from_zero_lt {t : ℝ} (ht : 0 < t) : 1+δ*t+B t < w+f t := by
  rcases le_or_gt t p with h|h
  · linarith only [P.small_neg_lt ht h,P.left t]
  have at_break_lt : 1+δ*p+B p < w+r/2 := by
    apply lt_of_mul_lt_mul_left _ P.hr.le
    linarith only [A_lt P.hp P.hr P.he,P.hw,P.he]
  have b := mul_nonneg (show 0 ≤ w-1/2 by linarith [P.range.1]) (sub_nonneg.mpr h.le)
  linarith only [P.right t,P.right_eq,at_break_lt,b,incr P.hp.le h.le]

end Domino.Row.Profile
