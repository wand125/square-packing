import DomWidth
import DomPotentialBase

noncomputable section
namespace Domino
open Tn5

variable {Z : ℝ} {A : Sq} {t v : ℝ}

private theorem sq_support (ha : A.Unit) (v : ℝ) :
    1 + v^2 ≤ 4*(A.w 1 v)^2 := by
  have e := ha.frame 1 v
  have e' : |A.c*1+A.s*v|^2+|A.c*v-A.s*1|^2=1+v^2 := by
    rw [sq_abs, sq_abs, e, one_pow]
  unfold Sq.w
  linarith only [e',mul_nonneg (abs_nonneg (A.c*1+A.s*v)) (abs_nonneg (A.c*v-A.s*1))]

private theorem Fpos (lt : t ≤ 3) : 0 ≤ Fpot t := by
  unfold Fpot
  split_ifs with h
  · exact le_min (by linarith) (le_min (by linarith) (by linarith [Cpot_range.1]))
  · exact le_rfl

private theorem large (zH : Z ≤ 5*Real.sqrt 2/2-1) (ha : A.Unit) (y : A.y ≤ Z/2) (eq : v^2=t^2) (lt : 3 < t) :
    3*(0.5-(Z/2-1))-Cpot ≤ A.w 1 v - t*(A.y-1)+Fpot t := by
  have wk : t/2 ≤ A.w 1 v := by
    nlinarith only [sq_support ha v, eq, A.w_nonneg 1 v, lt]
  have hm : t*(A.y-1) ≤ t*(Z/2-1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hm' := mul_nonneg (sub_nonneg.mpr lt.le)
    (show 0 ≤ 0.5-(Z/2-1) by linarith [rtRange.2])
  have fp : Fpot t = -Cpot := by
    unfold Fpot
    rw [if_neg (by linarith),if_neg lt.not_ge]
  linarith only [fp, hm, wk, hm']

private theorem any (zH : Z ≤ 5*Real.sqrt 2/2-1) (ha : A.Unit) (z : cut ≤ A.y) (y : A.y ≤ Z/2) (eq : v^2=t^2) :
    0.4 ≤ A.w 1 v - t*(A.y-1)+Fpot t := by
  rcases le_or_gt t 3 with b|b
  · have w : 0.4+0.3*|t| ≤ A.w 1 v := by
      have h : (0.4+0.3*|t|)^2 ≤ (A.w 1 v)^2 := by
        linarith only [sq_support ha v,eq,sq_abs t,sq_nonneg (0.3-0.4*|t|)]
      nlinarith only [h,A.w_nonneg 1 v,abs_nonneg t]
    have k := mul_le_mul (le_abs_self t) (show A.y-1 ≤ 0.3 by linarith [zH,rtRange.2])
      (show 0 ≤ A.y-1 by linarith [cut_range.1]) (abs_nonneg t)
    linarith only [w,k,Fpos b]
  linarith only [large zH ha y eq b,Cpot_range.2,zH,rtRange.2]

theorem core_width {A : Sq} {Z : ℝ} (hz : 1 + Real.sqrt 2 ≤ Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (ha : A.Unit) (z : cut ≤ A.y) (y : A.y ≤ Z/2) (u v : ℝ) :
    2 + Real.sqrt 2 - Z ≤ A.w 1 u - u*(A.y-1) + Fpot u +
      (A.w 1 (-v) - v*(A.y-1) + Fpot v) := by
  rcases le_or_gt u 3 with hu|hu
  · rcases le_or_gt v 3 with hv|hv
    · have ax : A.c*(2 + Real.sqrt 2 - Z) ≤ 1 := by
        linarith only [mul_le_mul_of_nonneg_left (show 2 + Real.sqrt 2 - Z ≤ 1 by linarith [zH,rtRange.2])
          ha.c_nonneg,ha.c_le]
      have safe : |1-A.y| < 1/2 := abs_lt.mpr
        ⟨by linarith [zH,rtRange.2],by linarith [cut_range.1]⟩
      have small : 2 + Real.sqrt 2 - Z ≤ Real.sqrt 2 - 2*|1-A.y| := by
        rw [abs_of_nonpos (by linarith [cut_range.1] : 1-A.y ≤ 0)]
        linarith
      obtain ⟨t,left,right⟩ := chord_endpoints ha (by linarith [zH,rtRange.2])
        ax (width_ineq ha safe.le small) safe
      have p := left.bound ha (-1) (-u)
      rw [Sq.w_neg] at p
      linarith only [p, right.bound ha 1 (-v), Fpos hu, Fpos hv]
    linarith only [any zH ha z y (t:=u) (v:=u) rfl, large zH ha y (neg_sq v) hv, zH,rtRange.2,Cpot_range.2]
  linarith only [large zH ha y (t:=u) (v:=u) rfl hu, any zH ha z y (t:=v) (v:=-v) (neg_sq v),zH,rtRange.2,Cpot_range.2]
end Domino
