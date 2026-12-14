import PotDefs

noncomputable section
namespace Domino.Row

private theorem sq_restore {x y : ℝ} (hx : 0 ≤ x) (hs : y^2 ≤ x^2) : y ≤ x := by
  by_contra! h
  nlinarith

private theorem square_small {m : ℝ} (h : 0 ≤ m) (hm : m ≤ 1/3) :
    (2+0.949*m)^2*(1+m^2) ≤ (2+m+m^2)^2 := by
  have h₃ := mul_nonneg (show 0 ≤ 1/9 - m^2 by nlinarith) h
  linarith only [h,h₃,sq_nonneg m,sq_nonneg (m^2)]

private theorem square_large {m : ℝ} (hm : 1/3 ≤ m) :
    (2.085+0.694*m)^2*(1+m^2) ≤ (2+m+m^2)^2 := by
  rcases le_or_gt m (4/3) with h|h
  · let z := m-1/3
    have hp : 0 ≤ z := by unfold z; linarith
    have hq : z ≤ 1 := by unfold z; linarith
    have h₂ := mul_nonneg hp (sub_nonneg.mpr hq)
    have h₃ := mul_nonneg hp h₂
    have h₄ := sq_nonneg (z^2)
    unfold z at hp h₂ h₃ h₄
    linarith only [hp,h₂,h₃,h₄]
  have h₁ : 0 ≤ m-4/3 := by linarith
  linarith only [h₁,sq_nonneg (m-4/3),pow_nonneg h₁ 3,sq_nonneg ((m-4/3)^2)]

theorem A_bound {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r) (he : r^2 = 1+m^2) :
    (2*r)*(1+δ*m+B m) ≤ 2+m+m^2 := by
  have hd := mul_le_mul_of_nonneg_right δrange.2.le hm
  rcases le_or_gt m (1/3) with h|h
  · have a : (2+0.949*m)*r ≤ 2+m+m^2 := by
      apply sq_restore (by positivity)
      rw [mul_pow, he]
      exact square_small hm h
    have b := mul_le_mul_of_nonneg_left
      (show 2*(1+δ*m+B m) ≤ 2+0.949*m by linarith [Bfirst m]) hr.le
    linarith only [a,b]
  have a : (2.085+0.694*m)*r ≤ 2+m+m^2 := by
    apply sq_restore (by positivity)
    rw [mul_pow,he]
    exact square_large h.le
  have b := mul_le_mul_of_nonneg_left
    (show 2*(1+δ*m+B m) ≤ 2.085+0.694*m by linarith [Bsecond m]) hr.le
  linarith only [a,b]

theorem quarter {p r : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 < r)
    (he : r^2 = 1+p^2) :
    (5+4*δ*p)*r ≤ 5+p+2*p^2 := by
  have b : 0 ≤ 3-4*p^2+15*p^3 := by
    rcases le_or_gt p (1/2) with h|h
    · nlinarith [pow_nonneg hp 3]
    · linarith only [mul_nonneg (show 0 ≤ 15*p-4 by linarith) (sq_nonneg p)]
  have a : (5+p/2)*r ≤ 5+p+2*p^2 := by
    apply sq_restore (by positivity)
    rw [mul_pow,he]
    linarith only [mul_nonneg hp (show 0 ≤ 17*(1-p)+(3-4*p^2+15*p^3) by linarith)]
  have d := mul_nonneg (show 0 ≤ 1/2-4*δ by linarith [δrange.2]) (mul_nonneg hp hr.le)
  linarith only [a,d]

theorem high_twin {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (he : r^2 = 1+p^2) :
    2*p*(1+Cpot) ≤ r*(1+p)-2*δ*(1+p^2) := by
  have h : 2*p*Real.sqrt 2 + (p-1)^2 ≤ r*(1+p) := by
    have hrs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    apply sq_restore (by positivity)
    rw [mul_pow,he]
    have k := mul_nonneg
      (show 0 ≤ 6-4*Real.sqrt 2 by linarith [rtRange.2])
      (mul_nonneg hp.le (sq_nonneg (p-1)))
    linarith only [k,congrArg (fun x : ℝ => 4*p^2*x) hrs]
  have l := mul_nonneg (show 0 ≤ 1-2*δ by linarith [δrange.2]) (sq_nonneg (p-1))
  linarith only [h,l,congrArg (fun x : ℝ => 2*p*x) δexact]

end Domino.Row
