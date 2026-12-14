import PotHighScalar
import PotProfile

noncomputable section
namespace Domino.Row

theorem incr {p t : ℝ} (hp : 0 ≤ p) (h : p ≤ t) :
    δ*t+B t ≤ δ*p+B p+(t-p)/2 := by
  have b := Bsub hp (sub_nonneg.mpr h)
  rw [add_sub_cancel] at b
  have c := mul_nonneg (show 0 ≤ 0.122-δ by linarith [δrange.2]) (sub_nonneg.mpr h)
  linarith only [b,c,Bfirst (t-p),h]

theorem inc_zero {d : ℝ} (hd : 0 ≤ d) : δ*d+B d ≤ d/2 := by
  have a := mul_nonneg (show 0 ≤ 0.122-δ by linarith [δrange.2]) hd
  linarith only [Bfirst d,a,hd]

namespace Profile
variable {f : ℝ → ℝ} {w p r q : ℝ} (P : Profile f w p r q)
include P

theorem at_break : 1+δ*p+B p ≤ w+r/2 := by
  apply le_of_mul_le_mul_left _ P.hr
  linarith only [A_bound P.hp.le P.hr P.he,P.hw,P.he]

private theorem small_pos {d : ℝ} (hd : 0 ≤ d) (h : d ≤ p) :
    1+δ*d+B d ≤ r + q*d := by
  let R := Real.sqrt (1+d^2)
  have he : R^2 = 1+d^2 := Real.sq_sqrt (by positivity)
  have hr : 0 < R := Real.sqrt_pos.2 (by positivity)
  have g := P.he
  have rk := P.hr
  have rd : R ≤ r := by nlinarith
  have a : d*(p-d) ≤ r*(r-R) := by
    linarith only [g,he,sq_nonneg (p-d),sq_nonneg (r-R)]
  have a' := mul_le_mul_of_nonneg_left a hr.le
  have b : 0 ≤ r*R-d*(1-d) := by
    have h₁ : 1 ≤ R := by nlinarith
    have h₂ : 1 ≤ r := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),sq_nonneg (d-1/2)]
  have c := mul_nonneg b (sub_nonneg.mpr rd)
  have e := A_bound hd hr he
  apply le_of_mul_le_mul_left _ (mul_pos rk hr)
  linarith only [a',c,congrArg (fun x : ℝ => R*d*x) P.hq,
    congrArg (fun x : ℝ => r*x) he,mul_le_mul_of_nonneg_left e rk.le]

private theorem small_neg {d : ℝ} (hd : 0 ≤ d) (h : d ≤ p) :
    1+δ*d+B d ≤ 2*w - q*d := by
  let R := Real.sqrt (1+d^2)
  have he : R^2 = 1+d^2 := Real.sq_sqrt (by positivity)
  have hr : 0 < R := Real.sqrt_pos.2 (by positivity)
  have e : d ≤ R := by nlinarith
  have j : r ≤ R+(p-d) := by
    nlinarith [P.he,P.hr,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h)]
  have k := mul_le_mul_of_nonneg_right j
    (show 0 ≤ 1+δ*d+B d by
      have := Bnonneg hd
      have : 0 ≤ δ := by linarith [δrange.1]
      positivity)
  have u := mul_le_mul_of_nonneg_left (inc_zero hd) (sub_nonneg.mpr h)
  apply le_of_mul_le_mul_left _ P.hr
  linarith only [k,u,A_bound hd hr he,P.hw,congrArg (fun x : ℝ => d*x) P.hq]

theorem same {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    1+δ*(t-s)+B (t-s) ≤ f s+f t := by
  have hd := sub_nonneg.mpr hst
  rcases le_or_gt p (t-s) with h|h
  · have a := mul_nonneg (show 0 ≤ w-q by linarith [P.range.1,P.qrange.1]) hs
    have b := mul_nonneg (show 0 ≤ w-1/2 by linarith [P.range.1]) (sub_nonneg.mpr h)
    linarith only [P.left s,P.right t,P.right_eq,P.at_break,a,b,incr P.hp.le h]
  rcases le_or_gt q 0 with hq|hq
  · linarith only [P.left s,P.left t,P.small_neg hd h.le,mul_nonpos_of_nonpos_of_nonneg hq hs]
  have hc := P.small_pos hd h.le
  rcases le_or_gt t p with ht|ht
  · linarith only [P.left s,P.left t,P.left_eq,hc,mul_nonneg hq.le (sub_nonneg.mpr ht)]
  have b := mul_nonneg (show 0 ≤ w-q by linarith [P.range.1,P.qrange.1]) (sub_nonneg.mpr ht.le)
  linarith only [P.left s,P.right t,P.left_eq,P.right_eq,hc,b]

end Profile
end Domino.Row
