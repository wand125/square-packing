import ElevenNear

noncomputable section
namespace Domino.Eleven.Data
open Tn5
variable (d : Data)

def ux (x y : ℝ) := d.c*x+d.s*y
def vy (x y : ℝ) := d.c*y-d.s*x
def co (a : Sq) := d.c*a.c+d.s*a.s
def si (a : Sq) := d.c*a.s-d.s*a.c
def tau (a : Sq) := d.si a / d.co a
def rad (a : Sq) := Real.sqrt (1+(d.tau a)^2)
def shifts (a : Sq) (u v : ℝ) : Move :=
  ⟨d.U a-u+d.tau a*d.V a, d.V a-v-d.tau a*d.U a, d.tau a⟩
def delta (a : Sq) := (d.c-d.s)/2-0.36*d.tau a
def ell := d.c/d.s

structure Angle (a : Sq) : Prop where
  unit : a.Unit
  pos : 0 < a.s
  lower : 0.68*a.c ≤ a.s
  upper : a.s ≤ 0.95*a.c

variable {d : Data} {a : Sq}

theorem rad_pos (d : Data) (a : Sq) : 0 < d.rad a := by
  unfold rad
  positivity

theorem rad_eq (d : Data) (a : Sq) : (d.rad a)^2 = 1 + (d.tau a)^2 :=
  Real.sq_sqrt (by positivity)

theorem rad_min (d : Data) (a : Sq) : 1 ≤ d.rad a := by
  nlinarith only [d.rad_pos a, d.rad_eq a, sq_nonneg (d.tau a)]

theorem Angle.cop (h : Angle a) (d : Data) : 0 < d.co a :=
  add_pos (mul_pos d.cp h.unit.c_pos) (mul_pos d.sp h.pos)

theorem Angle.normal (h : Angle a) (d : Data) : (d.co a)^2+(d.si a)^2=1 := by
  unfold co si
  linear_combination (a.c^2+a.s^2)*d.circle+h.unit.1

theorem Angle.unscale (h : Angle a) (d : Data) : d.rad a*d.co a = 1 := by
  have h0 := h.cop d
  have h1 : d.tau a*d.co a = d.si a := div_mul_cancel₀ _ h0.ne'
  have h2 : (d.rad a*d.co a)^2 = 1 := by
    rw [mul_pow, d.rad_eq, add_mul, one_mul, ← mul_pow, h1]
    exact h.normal d
  nlinarith only [h2,mul_pos (d.rad_pos a) h0]

theorem Angle.rescale (h : Angle a) (d : Data) : d.rad a*d.si a = d.tau a := by
  apply mul_right_cancel₀ (h.cop d).ne'
  rw [show d.tau a*d.co a = d.si a by exact div_mul_cancel₀ _ (h.cop d).ne']
  linear_combination d.si a * h.unscale d

theorem Angle.coords (h : Angle a) (d : Data) :
    d.rad a*a.c = d.c - d.s*d.tau a ∧ d.rad a*a.s=d.s+d.c*d.tau a := by
  have b := h.unscale d
  have c := h.rescale d
  unfold co at b
  unfold si at c
  constructor
  · linear_combination d.c*b - d.s*c - d.rad a*a.c*d.circle
  linear_combination d.s*b + d.c*c - d.rad a*a.s*d.circle

theorem Angle.transform (h : Angle a) (d : Data) (x y : ℝ) :
    d.rad a * dx a x y = d.ux x y-d.U a+d.tau a*(d.vy x y-d.V a) ∧
    d.rad a * dy a x y = d.vy x y-d.V a-d.tau a*(d.ux x y-d.U a) := by
  obtain ⟨e,f⟩ := h.coords d
  unfold dx dy ux vy U V
  constructor
  · linear_combination (x-a.x)*e+(y-a.y)*f
  linear_combination (y-a.y)*e-(x-a.x)*f

end Domino.Eleven.Data

namespace Domino.Eleven.Data
open Tn5
variable {a b : Sq} {x y : ℝ}

theorem angle {xl xh yl yh t T : ℝ} (hu : a.Unit)
    (h : Band a xl xh yl yh t T) (lo : 0.68 ≤ t) (hi : T ≤ 0.95) : Angle a := by
  have l := (mul_le_mul_of_nonneg_right lo hu.c_pos.le).trans h.tl
  exact ⟨hu,lt_of_lt_of_le (mul_pos (by norm_num) hu.c_pos) l,l,
    h.th.trans (mul_le_mul_of_nonneg_right hi hu.c_pos.le)⟩

variable (h : Angle a) (d : Data)
include h

theorem Angle.ta : -0.105 ≤ d.tau a ∧ d.tau a ≤ 0.059 := by
  unfold tau
  rw [le_div_iff₀ (h.cop d), div_le_iff₀ (h.cop d)]
  unfold si co
  have u := h.unit.c_pos.le
  have v := h.pos.le
  constructor <;> linarith only [h.lower,h.upper,h.unit.c_pos,
    mul_le_mul_of_nonneg_right d.rc.1 u,mul_le_mul_of_nonneg_right d.rc.2 u,
    mul_le_mul_of_nonneg_right d.rc.1 v,mul_le_mul_of_nonneg_right d.rc.2 v,
    mul_le_mul_of_nonneg_right d.rs.1 u,mul_le_mul_of_nonneg_right d.rs.2 u,
    mul_le_mul_of_nonneg_right d.rs.1 v,mul_le_mul_of_nonneg_right d.rs.2 v]

theorem Angle.Rmax : d.rad a ≤ 1.006 := by
  have t := h.ta d
  have p := mul_nonneg (sub_nonneg.mpr t.1) (sub_nonneg.mpr t.2)
  nlinarith only [p,d.rad_eq a,t.1]

theorem Angle.zero (e : d.tau a=0) : a.c=d.c ∧ a.s=d.s := by
  have b : d.rad a=1 := by simp [rad,e]
  simpa [b,e] using h.coords d

/-- Keep only the quadratic loss, uniformly for both signs of the tilt. -/
theorem Angle.width : d.W+d.tau a*d.delta a ≤ a.h := by
  have cap : a.h ≤ 0.72 := by
    have hi := h.unit.h_hi
    unfold Tn5.k at hi
    linarith only [hi,sq_nonneg (Real.sqrt 2-1.44),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have e : d.rad a*a.h=d.W+d.tau a*((d.c-d.s)/2) := by
    unfold Sq.h W
    rw [abs_of_pos h.pos]
    linarith only [(h.coords d).1,(h.coords d).2]
  unfold delta
  linarith only [e,d.rad_eq a,sq_nonneg (d.rad a-1),
    mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr (d.rad_min a))]

end Domino.Eleven.Data
