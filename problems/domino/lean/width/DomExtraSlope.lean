import DomBase

/-! A quantitative estimate at the first corner of a shallow square. -/
noncomputable section
namespace Domino.Extra

theorem at_corner {w p r z : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (e : r^2 = 1+p^2) (hw : 2*r*w = 1+p)
    (ht : z ≤ 3-2*Real.sqrt 2)
    (angles : p ≤ 0.18 ∨ (p ≤ 0.375 ∧ z ≤ 0.152)) :
    1+(0.32+z)*p ≤ r/2+w := by
  have r0 : 1 ≤ r := by nlinarith only [e,hr,sq_nonneg p]
  have r1 : r-1 ≤ p^2/2 := by linarith only [e,sq_nonneg (r-1)]
  apply le_of_mul_le_mul_left _ hr
  rcases angles with a|⟨a,b⟩
  · have k : r-1 ≤ 2*(0.18-z) := by
      linarith only [a,r1,mul_le_mul_of_nonneg_right a hp,ht,rtRange.1]
    have k' : r-1 ≤ 2*r*(0.18-z) := by
      have d := mul_nonneg (sub_nonneg.mpr r0) (show 0 ≤ 0.18-z by linarith [rtRange.1])
      linarith only [d,k]
    linarith only [hw,sq_nonneg (r-1),mul_le_mul_of_nonneg_right k' hp]
  have ph := mul_le_mul_of_nonneg_right a hp
  have hpoly : 0 ≤ 0.148875+0.397*p-0.2*p^2 := by linarith only [ph,hp]
  have k : 0.944*r-1 ≤ 0.2*p^3 := by
    linarith only [r1,mul_nonneg (sub_nonneg.mpr a) hpoly]
  have w1 : 0.45*p^2 ≤ r-1 := by
    have b1 := mul_nonneg (sub_nonneg.mpr r0) (show 0 ≤ 1-0.45*(r+1) by linarith only [r1,ph,a])
    linarith only [b1,e]
  have w2 : 0.2*p^4 ≤ (r-1)^2 := by
    have b2 := mul_nonneg (sub_nonneg.mpr w1) (show 0 ≤ r-1+0.45*p^2 by linarith only [r0,sq_nonneg p])
    linarith only [b2,sq_nonneg (p^2)]
  linarith only [hw,w2,mul_le_mul_of_nonneg_right k hp,
    mul_le_mul_of_nonneg_right b (mul_nonneg hr.le hp)]

end Domino.Extra
