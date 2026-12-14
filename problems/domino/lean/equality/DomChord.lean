import DomBase

/-! Horizontal test chords in rotated squares. The center selection is
adapted from the local TenChord proof, with arbitrary line, length and sign. -/
noncomputable section
namespace Domino
open Tn5
variable {c p w d Y : ℝ} {A : Sq}

theorem scale_unit {D : ℝ} (h : 2*|d| ≤ D) :
    ∃ k : ℝ, |k| ≤ 1 ∧ d=k*D/2 := by
  rcases lt_or_eq_of_le (show 0 ≤ D by linarith [abs_nonneg d,h]) with e|e
  · refine ⟨2*d/D,?_,?_⟩
    · rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos e,
        div_le_iff₀ e,one_mul]
      exact h
    rw [div_mul_cancel₀ _ e.ne']
    ring
  refine ⟨0,by norm_num,?_⟩
  have z : d=0 := abs_eq_zero.mp (by linarith [abs_nonneg d])
  linarith

theorem choose_center
    (axis : c*w ≤ 1) (pos : 0 < w) (x : p ≤ c) (e : c^2+p^2=1)
    (u : 2*|d| ≤ c+p-2*c*p*w) :
    ∃ t : ℝ, 2*|c*t+p*d| ≤ 1-c*w ∧ 2*|c*d-p*t| ≤ 1-p*w := by
  obtain ⟨k,b,r⟩ := scale_unit u
  let t := k*(c*(1-c*w)-p*(1-p*w))/2
  have l : c*t+p*d=k*(1-c*w)/2 := by
    unfold t
    rw [r]
    linear_combination (k*(1-c*w)/2)*e
  have g : c*d-p*t=k*(1-p*w)/2 := by
    unfold t
    rw [r]
    linear_combination (k*(1-p*w)/2)*e
  have single (u : ℝ) (a : u*w ≤ 1) : 2*|k*(1-u*w)/2| ≤ 1-u*w := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
      abs_of_nonneg (sub_nonneg.mpr a)]
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr a)]
  refine ⟨t,?_,?_⟩
  · rw [l]; exact single c axis
  rw [g]
  exact single p ((mul_le_mul_of_nonneg_right x pos.le).trans axis)

theorem center_signed (u : A.Unit) (pos : 0 < w) (axis : A.c*w ≤ 1)
    (fit : 2*|Y-A.y| ≤ A.c+|A.s|-2*A.c*|A.s| *w) :
    ∃ t : ℝ, 2*|A.c*t+A.s*(Y-A.y)| ≤ 1-A.c*w ∧
      2*|A.c*(Y-A.y)-A.s*t| ≤ 1-|A.s| *w := by
  have e : A.c^2+|A.s|^2=1 := by rw [sq_abs,u.1]
  obtain ⟨t,a,b⟩ := choose_center axis pos u.2 e fit
  rcases le_total 0 A.s with f|f
  · rw [abs_of_nonneg f] at a b ⊢
    exact ⟨t,a,b⟩
  rw [abs_of_nonpos f] at a b ⊢
  refine ⟨-t,?_,?_⟩
  · rw [show A.c*(-t)+A.s*(Y-A.y) = -(A.c*t+ -A.s*(Y-A.y)) by ring,abs_neg]
    exact a
  rw [show A.s*(-t)= -A.s*t by ring]
  exact b

theorem axis_strict {t e : ℝ} (h : 2*|e| ≤ 1-|c| *w)
    (p : c ≠ 0) (i : |t| < w/2) : |e+c*t| < 1/2 := by
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  linarith only [h,mul_lt_mul_of_pos_left i (abs_pos.mpr p)]

theorem chord (u : A.Unit) (pos : 0 < w) (axis : A.c*w ≤ 1)
    (fit : 2*|Y-A.y| ≤ A.c+|A.s|-2*A.c*|A.s| *w) (safe : |Y-A.y| < 1/2) :
    ∃ t : ℝ, ∀ x ∈ Set.Ioo (t-w/2) (t+w/2), A.Inn x Y := by
  obtain ⟨t,a,b⟩ := center_signed u pos axis fit
  refine ⟨A.x+t,?_⟩
  intro x hx
  have i : |x-A.x-t| < w/2 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  constructor
  · rw [show A.c*(x-A.x)+A.s*(Y-A.y)=A.c*t+A.s*(Y-A.y)+A.c*(x-A.x-t) by ring]
    exact axis_strict (by rwa [abs_of_nonneg u.c_nonneg]) u.c_pos.ne' i
  by_cases z : A.s=0
  · have cc : A.c=1 := by nlinarith only [z,u.1,u.c_pos]
    simpa only [cc,z,one_mul,zero_mul,sub_zero] using safe
  rw [show A.c*(Y-A.y)-A.s*(x-A.x)=A.c*(Y-A.y)-A.s*t+(-A.s)*(x-A.x-t) by ring]
  exact axis_strict (by rwa [abs_neg]) (neg_ne_zero.mpr z) i

end Domino
