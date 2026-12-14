import DomBand
import DomExtraSlope

/-! Small slopes permit an extended row. This file is independent of the
    exact piecewise definition of the correcting function. -/
noncomputable section
namespace Domino.Extra
open Tn5

/-- The coefficient q is half the difference of the two direction cosines. -/
structure Incline (f : ℝ → ℝ) (w p r q z : ℝ) : Prop where
  hp : 0 ≤ p
  hp' : p ≤ 0.375
  hz : 0 ≤ z
  hz' : z ≤ 3-2*Real.sqrt 2
  hw : 1/2 ≤ w
  hr : 1 ≤ r
  hq : 0.29 ≤ q
  hq' : q ≤ 0.5
  left : ∀ t, w-q*t ≤ f t
  right : ∀ t, q+w*t ≤ f t
  eqL : w-q*p = r/2
  eqR : q+w*p = r/2
  slope : 1+(0.32+z)*p ≤ r/2+w
  mixed : 1+0.53*(0.5-q)+z*p ≤ r/2+w

private theorem small_scalar {f : ℝ → ℝ} {w p r q z : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (e : r^2 = 1+p^2)
    (hw : 2*r*w = 1+p) (hq : 2*r*q = 1-p) (hl : 1/2 ≤ w)
    (hz : 0 ≤ z) (ht : z ≤ 3-2*Real.sqrt 2)
    (angles : p ≤ 0.18 ∨ (p ≤ 0.375 ∧ z ≤ 0.152))
    (left : ∀ t, w-q*t ≤ f t) (right : ∀ t, q+w*t ≤ f t) :
    Incline f w p r q z := by
  have H : p ≤ 0.375 := by rcases angles with a|a <;> linarith [a]
  have r0 : 1 ≤ r := by nlinarith only [e,hr,sq_nonneg p]
  have r1 : r-1 ≤ p^2/2 := by linarith only [e,sq_nonneg (r-1)]
  have ph := mul_le_mul_of_nonneg_right H hp
  have Q : 0.29 ≤ q := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hq,H,r1,ph]
  have q1 : q ≤ 0.5 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hq,hp,r0]
  have sl := at_corner hp hr e hw ht angles
  refine ⟨hp,H,hz,ht,hl,r0,Q,q1,left,right,?_,?_,sl,?_⟩
  · apply mul_left_cancel₀ hr.ne'
    linarith only [hw,e,congrArg (fun x : ℝ => x*p) hq]
  · apply mul_left_cancel₀ hr.ne'
    linarith only [hq,e,congrArg (fun x : ℝ => x*p) hw]
  have m := mul_nonneg (sub_nonneg.mpr r0) (sub_nonneg.mpr q1)
  linarith only [sl,m,hq,r1,ph,hp]

private theorem make {f : ℝ → ℝ} {c s z : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (e : c^2+s^2=1)
    (hl : 1/2 ≤ (c+s)/2) (hz : 0 ≤ z) (ht : z ≤ 3-2*Real.sqrt 2)
    (angles : s ≤ 0.18*c ∨ (s ≤ 0.375*c ∧ z ≤ 0.152))
    (form : ∀ t, f t = (|c+s*t|+|c*t-s|)/2) :
    Incline f ((c+s)/2) (s/c) (1/c) ((c-s)/2) z := by
  refine small_scalar (div_nonneg hs hc.le) (one_div_pos.mpr hc) ?_ ?_ ?_ hl hz ht ?_ ?_ ?_
  · field_simp
    linarith only [e]
  · field_simp
  · field_simp
  · simpa only [div_le_iff₀ hc] using angles
  · intro t
    rw [form]
    linarith only [le_abs_self (c+s*t),neg_le_abs (c*t-s)]
  intro t
  rw [form]
  linarith only [le_abs_self (c+s*t),le_abs_self (c*t-s)]

theorem oriented {A : Sq} (u : A.Unit) (lo : cut < A.y) (z : A.y ≤ cut' A) :
    (∃ w p r q, Incline (A.w 1) w p r q (A.y-1)) ∨
    (∃ w p r q, Incline (fun t => A.w 1 (-t)) w p r q (A.y-1)) := by
  have l : 0 ≤ A.y-1 := by linarith [cut_range.1]
  have h : A.y-1 ≤ 3-2*Real.sqrt 2 := by linarith [(cut'_bounds A).2]
  have angles : |A.s| ≤ 0.18*A.c ∨ (|A.s| ≤ 0.375*A.c ∧ A.y-1 ≤ 0.152) := by
    unfold cut' at z
    split_ifs at z with a b
    · exact Or.inl a
    · exact Or.inr ⟨b,by linarith⟩
    exact (lo.not_ge z).elim
  have e : A.c^2+|A.s|^2=1 := by rw [sq_abs,u.1]
  rcases le_total 0 A.s with s|s
  · left
    refine ⟨_,_,_,_,make u.c_pos (abs_nonneg A.s) e u.h_lo l h angles ?_⟩
    intro t
    simp [Sq.w,abs_of_nonneg s]
  right
  refine ⟨_,_,_,_,make u.c_pos (abs_nonneg A.s) e u.h_lo l h angles ?_⟩
  intro t
  unfold Sq.w
  rw [abs_of_nonpos s,show A.c*1+A.s*(-t) = A.c+(-A.s)*t by ring,
    show A.c*(-t)-A.s*1 = -(A.c*t-(-A.s)) by ring,abs_neg]

end Domino.Extra
