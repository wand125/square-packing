import DomExtraScalar

/-! Independent lower bounds for the two supporting lines, for either sign of
    the inclination of the square. -/
noncomputable section
namespace Domino.Extra
open Tn5

structure Margins (F : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ x → F x ≤ 0
  modest : ∀ x, 0 ≤ x → x ≤ 12/5 → 0 ≤ F x
  steep : ∀ x, 12/5 < x → -0.172 ≤ F x
  slope : ∀ x, x ≤ 0 → F x ≤ -0.32*x
  cap : ∀ x, x ≤ 0 → F x ≤ 3-2*Real.sqrt 2
  lower : ∀ x p, 0 ≤ p → p ≤ 0.375 → p ≤ -x → 0.32*p ≤ F x

variable {F f : ℝ → ℝ} {w p r q z : ℝ} (I : Incline f w p r q z) (B : Margins F)
include I B

private theorem front_out (u : ℝ) :
    1-r/2+z*p ≤ f u+z*u-F u := by
  have a : 0 ≤ q-z := by linarith only [I.hq,I.hz',rtRange.1]
  have b : 0 ≤ w+z := by linarith only [I.hw,I.hz]
  rcases le_total 0 u with h|h
  · rcases le_total u p with t|t
    · linarith only [B.pos u h,I.left u,I.eqL,I.hr,mul_nonneg (sub_nonneg.mpr t) a]
    linarith only [B.pos u h,I.right u,I.eqR,I.hr,mul_nonneg (sub_nonneg.mpr t) b]
  rcases le_total (-0.53) u with t|t
  · have e := mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr I.hq')
    have k := mul_nonneg (neg_nonneg.mpr h)
      (show 0 ≤ 0.5-z-0.32 by linarith only [I.hz',rtRange.1])
    linarith only [I.mixed,I.left u,B.slope u h,e,k]
  linarith only [I.mixed,I.left u,B.cap u h,I.hz',rtRange.1,mul_nonneg (sub_nonneg.mpr t) a]

private theorem front_in (v : ℝ) :
    r/2-z*p ≤ f v-z*v+F v := by
  have a : 0 ≤ q+z := by linarith only [I.hq,I.hz]
  have b : 0 ≤ w-z := by linarith only [I.hw,I.hz',rtRange.1]
  have base : r/2-z*p ≤ w := by linarith only [I.eqL,mul_nonneg I.hp a]
  rcases le_total v 0 with h|h
  · have m := B.lower v 0 le_rfl (by norm_num) (neg_nonneg.mpr h)
    linarith only [base,I.left v,m,mul_nonneg (neg_nonneg.mpr h) a]
  rcases le_or_gt v (12/5) with t|t
  · rcases le_total v p with g|g
    · linarith only [I.left v,I.eqL,B.modest v h t,mul_nonneg (sub_nonneg.mpr g) a]
    linarith only [I.right v,I.eqR,B.modest v h t,mul_nonneg (sub_nonneg.mpr g) b]
  have e := mul_nonneg (sub_nonneg.mpr I.hw) (show 0 ≤ v-1 by linarith only [t])
  have d := mul_nonneg h (show 0 ≤ 0.172-z by linarith only [I.hz',rtRange.1])
  linarith only [base,I.right v,B.steep v t,I.hq,e,d,t]

private theorem back_out (u : ℝ) :
    r/2-(z+0.32)*p ≤ f (-u)+z*u-F u := by
  have a : 0 ≤ q+z := by linarith only [I.hq,I.hz]
  have b : 0 ≤ w-z-0.32 := by linarith only [I.hw,I.hz',rtRange.1]
  rcases le_total 0 u with h|h
  · linarith only [I.left (-u),I.eqL,B.pos u h,mul_nonneg h a,mul_nonneg I.hp a,I.hp]
  rcases le_total (-u) p with t|t
  · have e := mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ q+z+0.32 by linarith only [a])
    linarith only [I.left (-u),I.eqL,B.slope u h,e]
  linarith only [I.right (-u),I.eqR,B.slope u h,mul_nonneg (sub_nonneg.mpr t) b]

private theorem back_in (v : ℝ) :
    1-r/2+(z+0.32)*p ≤ f (-v)-z*v+F v := by
  have a : 0 ≤ q-z-0.110 := by linarith only [I.hq,I.hz',rtRange.1]
  rcases le_total 0 v with h|h
  · have e := mul_nonneg h a
    rcases le_or_gt v (12/5) with t|t
    · linarith only [I.slope,I.left (-v),B.modest v h t,h,e]
    linarith only [I.slope,I.left (-v),B.steep v t,t,e]
  rcases le_total p (-v) with t|t
  · have e := mul_nonneg (sub_nonneg.mpr t)
      (show 0 ≤ w+z by linarith only [I.hw,I.hz])
    linarith only [I.right (-v),I.eqR,I.hr,B.lower v p I.hp I.hp' t,e]
  have m := B.lower v (-v) (neg_nonneg.mpr h) (t.trans I.hp') le_rfl
  rcases le_total q (z+0.32) with j|j
  · have e := mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr j)
    linarith only [I.slope,I.left (-v),m,e]
  have e := mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr j)
  linarith only [I.left (-v),I.eqL,I.hr,m,e]

omit I in
theorem bound {A : Sq} (u : A.Unit) (lo : cut < A.y) (z : A.y ≤ cut' A) (v t : ℝ) :
    1 + F t - F v ≤ A.w 1 v + A.w 1 t + (t-v)*(A.y-1) := by
  rcases oriented u lo z with ⟨w,p,r,q,h⟩|⟨w,p,r,q,h⟩
  · linarith only [front_out h B t,front_in h B v]
  have a := back_out h B t
  have b := back_in h B v
  simp only [neg_neg] at a b
  linarith only [a,b]

end Domino.Extra
