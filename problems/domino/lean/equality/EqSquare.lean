import EqBase

noncomputable section
namespace Domino.Equal
open Tn5
variable {Z : ℝ} {A : Sq} {u v : ℝ}

private theorem no_slack (hz : 1 + Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (ha : A.Unit) (z : cut ≤ A.y) (y : A.y ≤ Z/2)
    (r : reached A Z u v) :
    A.c+|A.s|-2*A.c*|A.s| * gap Z ≤ 2*(A.y-1) := by
  by_contra! bad
  let e := min (1-gap Z) (A.c+|A.s|-2*A.c*|A.s| * gap Z-2*(A.y-1))
  have ge : 0 < e := lt_min (sub_pos.mpr (gap_range hz zH).2) (sub_pos.mpr bad)
  have eh : e ≤ 1-gap Z := min_le_left _ _
  have el : e ≤ A.c+|A.s|-2*A.c*|A.s| * gap Z-2*(A.y-1) := min_le_right _ _
  have w : 0 < gap Z+e := by linarith [(gap_range hz zH).1]
  have ax : A.c*(gap Z+e) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right ha.c_le w.le,eh]
  have b : 2*A.c*|A.s| ≤ 1 := by
    nlinarith only [sq_abs A.s,ha.1,sq_nonneg (A.c-|A.s|)]
  have fit : 2*|1-A.y| ≤ A.c+|A.s|-2*A.c*|A.s| *(gap Z+e) := by
    rw [abs_of_nonpos (show 1-A.y ≤ 0 by linarith [cut_range.1])]
    linarith only [el,mul_le_mul_of_nonneg_right b ge.le]
  have safe : |1-A.y| < 1/2 := abs_lt.mpr
    ⟨by linarith [rtRange.2],by linarith [cut_range.1]⟩
  obtain ⟨t,left,right⟩ := chord_endpoints ha w ax fit safe
  have p := left.bound ha (-1) (-u)
  rw [Sq.w_neg] at p
  linarith only [p,right.bound ha 1 (-v),ge,free_charge r (slopes_le zH ha z y r)]

private theorem exact_sum (hz : 1 + Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (ha : A.Unit) (z : cut ≤ A.y) (y : A.y ≤ Z/2)
    (r : reached A Z u v) : A.c+|A.s| = Real.sqrt 2 := by
  have b := no_slack hz zH ha z y r
  rw [phase_sq ha] at b
  let p := A.c+|A.s|
  have p0 : 1 ≤ p := by have h:=ha.h_lo;unfold Sq.h at h;unfold p;linarith
  have p1 : p ≤ Real.sqrt 2 := by
    have h:=ha.h_hi;unfold Sq.h k at h;unfold p;linarith
  have size : 0 < (Real.sqrt 2+p)*gap Z-1 := by
    have k := mul_le_mul (show 2 ≤ Real.sqrt 2+p by linarith [rtRange.1])
      (gap_range hz zH).1.le (by norm_num) (by linarith [rtRange.1])
    linarith
  apply le_antisymm p1
  by_contra! h
  have e := mul_pos (sub_pos.mpr h) size
  have k := congrArg (fun x : ℝ => x * gap Z) (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))
  have f : gap Z = 2+Real.sqrt 2-Z := rfl
  unfold p at e
  linarith only [e,b,y,k,f]

theorem exact_position (hz : 1 + Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (ha : A.Unit) (z : cut ≤ A.y) (y : A.y ≤ Z/2)
    (r : reached A Z u v) :
    A.y = Z/2 ∧ A.c = Real.sqrt 2/2 ∧ |A.s| = Real.sqrt 2/2 := by
  have p := exact_sum hz zH ha z y r
  have b := no_slack hz zH ha z y r
  rw [phase_sq ha,p,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)] at b
  have e := congrArg (fun x : ℝ => x^2) p
  have eq : A.c = |A.s| := by
    nlinarith only [e, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),ha.1,sq_abs A.s]
  unfold gap at b
  refine ⟨?_,?_,?_⟩ <;> linarith
end Domino.Equal
