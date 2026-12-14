import PotProfile

noncomputable section
namespace Domino.Row

private theorem square_B {p : ℝ} (h : 1/3 ≤ p) :
    ((1-(9*p/40+17/400))*(1+p))^2 ≤ (1+(9*p/40+17/400))^2*(1+p^2) := by
  have h₁ := sub_nonneg.mpr h
  linarith only [h₁,sq_nonneg (p-1/3),pow_nonneg h₁ 3]

private theorem Q_const {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (he : r^2=1+p^2) :
    (1-Cpot)*(1+p) ≤ (1+Cpot)*r := by
  have e : 1+p ≤ Real.sqrt 2*r := by
    have e' : (Real.sqrt 2*r)^2 = 2*(1+p^2) := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),he]
    nlinarith [sq_nonneg (p-1),mul_nonneg (Real.sqrt_nonneg 2) hr.le]
  have k := mul_le_mul_of_nonneg_left e (show 0 ≤ 1-Cpot by linarith [Cpot_range.2])
  have u : (1-Cpot)*Real.sqrt 2 = 1+Cpot := by
    unfold Cpot
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [k,congrArg (fun x : ℝ => x*r) u]

private theorem square_first {p : ℝ} (hp : 5/12 ≤ p) :
    ((1-0.32*p)*(1+p))^2 ≤ (1+0.32*p)^2*(1+p^2) := by
  have ht : 0 ≤ p - 5/12 := by linarith
  linarith only [ht,sq_nonneg (p-5/12),pow_nonneg ht 3]

private theorem Q_large {p r : ℝ} (hp : 5/12 ≤ p) (hr : 0 < r) (he : r^2=1+p^2) :
    (1-B p)*(1+p) ≤ (1+B p)*r := by
  rw [B,min_def]
  split
  · have h : 0 ≤ (1+0.32*p)*r := mul_nonneg (by linarith) hr.le
    have s := square_first hp
    rw [← he,← mul_pow] at s
    by_contra! b
    nlinarith only [h,s,b]
  rw [min_def]
  split
  · have h : 0 ≤ (1+(9*p/40+17/400))*r := mul_nonneg (by linarith) hr.le
    have s := square_B (show (1:ℝ)/3 ≤ p by linarith)
    rw [← he,← mul_pow] at s
    by_contra! b
    nlinarith only [h,s,b]
  exact Q_const (by linarith) hr he

private theorem small_square {p : ℝ} (hp : 0 < p) (h : p ≤ 5/12) :
    (17/5+0.68*p)^2*(1+p^2) ≤ (17/5+p+p^2)^2 := by
  have a : 0 ≤ 272/125-(2639/625)*p-(328/125)*p^2+(336/625)*p^3 := by
    let z := 5/12-p
    have e : 0 ≤ z := sub_nonneg.mpr h
    have v : 0 ≤ z*(1-z) := mul_nonneg e (by unfold z; linarith)
    have t := mul_nonneg e v
    unfold z at e v t
    linarith only [e,v,t]
  linarith only [mul_nonneg hp.le a]

namespace Profile
variable {f : ℝ → ℝ} {w p r q : ℝ} (P : Profile f w p r q)
include P

private theorem floor_pair {b : ℝ} (hb : (1-b)*(1+p) ≤ (1+b)*r) :
    p*(1-b) ≤ (1+p)*r/2 - (1+p^2)*(1-w) := by
  have a : p*(1-b) ≤ r*(1+p-r) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+p+r by linarith [P.hp,P.hr])
    linarith only [mul_le_mul_of_nonneg_left hb P.hp.le,
      congrArg (fun x : ℝ => r*x) P.he]
  linarith only [a,P.he,congrArg (fun x : ℝ => r*x) P.hw,
    congrArg (fun x : ℝ => w*x) P.he]

theorem floor_C : p*(1-Cpot) ≤ (1+p)*r/2 - (1+p^2)*(1-w) :=
  P.floor_pair (Q_const P.hp P.hr P.he)

theorem floor_B (h : 5/12 ≤ p) : p*(1-B p) ≤ (1+p)*r/2 - (1+p^2)*(1-w) :=
  P.floor_pair (Q_large h P.hr P.he)

theorem floor_cutoff (h : p ≤ 5/12) :
    1 ≤ r/2-p*(1-w)+B p + (w+(12/5)*q-(12/5)*(1-w)) := by
  have a : (17/5+0.68*p)*r ≤ 17/5+p+p^2 := by
    have e := small_square P.hp h
    rw [← P.he,← mul_pow] at e
    by_contra! b
    nlinarith [P.hp]
  rw [Bsmall h]
  apply le_of_mul_le_mul_left _ P.hr
  linarith only [a,P.he,P.hw,P.hq,congrArg (fun x : ℝ => p*x) P.hw]

end Profile
end Domino.Row
