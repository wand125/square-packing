import DomTwinCap
import DomTwinSteep

/-! Both middle chords, with a strict bonus for small angles. -/
noncomputable section
namespace Domino
open Tn5
variable {A : Sq} {y Z : ℝ}

/-- Two affine chord lengths can be bounded at their mean distance. -/
private theorem neither_cap (u : A.Unit) (hs : A.s ≠ 0)
    (zH : Z ≤ 4-Real.sqrt 2) (y : ℝ) :
    6*Real.sqrt 2-2-2*Z ≤ (A.c+|A.s|-2*(y-D))/(2*A.c*|A.s|) +
       (A.c+|A.s|-2*(Z-y-D))/(2*A.c*|A.s|) := by
  have pos : 0 < 2*A.c*|A.s| := mul_pos (mul_pos (by norm_num) u.c_pos) (abs_pos.mpr hs)
  have b := width_ineq u (δ:=Z/2-D) (w:=3*Real.sqrt 2-1-Z)
    (by unfold D;linarith [rtRange.1]) (by unfold D;linarith)
  rw [← add_div]
  apply (le_div_iff₀ pos).mpr
  linarith only [b]

theorem twin {A : Sq} {Z y : ℝ} (u : A.Unit) (lo : cut' A < y)
    (hi : y < Z - cut' A) (zH : Z ≤ 4-Real.sqrt 2) :
    6*Real.sqrt 2-2-2*Z ≤ clip A (y-D) + clip A (Z-y-D) := by
  have two : 6*Real.sqrt 2-2-2*Z ≤ 2 := by
    have b := (cut'_bounds A).1
    unfold cut D at b
    linarith only [lo,hi,b]
  unfold clip
  by_cases hs : A.s = 0
  · rw [if_pos hs,if_pos hs]
    linarith only [two]
  rw [if_neg hs,if_neg hs]
  refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
  rw [min_add,add_min,add_min]
  have one : 1 ≤ 1/A.c := (le_div_iff₀ u.c_pos).mpr (by simpa using u.c_le)
  exact le_min (le_min (by linarith only [two,one])
    (Twin.one_cap u (y:=Z-y) (by linarith only [lo]) zH hs).1)
    (le_min (by rw [add_comm]; exact (Twin.one_cap u hi zH hs).1) (neither_cap u hs zH y))



private theorem small_angle (u : A.Unit) (h : |A.s| ≤ 0.73*A.c) :
    A.c+|A.s| ≤ 1.3975 := by
  have e : A.c^2 + |A.s|^2 = 1 := by rw [sq_abs,u.1]
  have b := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ A.c-0.73*|A.s| by linarith [u.2,abs_nonneg A.s])
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [e,b]

private theorem neither_small (u : A.Unit) (hs : A.s ≠ 0)
    (zH : Z ≤ 4-Real.sqrt 2) (h : |A.s| ≤ 0.73*A.c) (y : ℝ) :
    7-4*Real.sqrt 2 < (A.c+|A.s|-2*(y-D))/(2*A.c*|A.s|) +
       (A.c+|A.s|-2*(Z-y-D))/(2*A.c*|A.s|) := by
  have pos : 0 < 2*A.c*|A.s| := mul_pos (mul_pos (by norm_num) u.c_pos) (abs_pos.mpr hs)
  have b : 1 ≤ A.c+|A.s| := by
    have e := u.h_lo
    unfold Sq.h at e
    linarith
  have t := small_angle u h
  have box := mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr b)
  refine lt_trans (b:= (1.3432:ℝ)) (by linarith only [rtRange.1]) ?_
  rw [← add_div]
  apply (lt_div_iff₀ pos).mpr
  rw [phase_sq u]
  unfold D
  linarith only [t,box,zH,rtRange.1]

theorem twin_small {A : Sq} {Z y : ℝ} (u : A.Unit) (lo : cut' A < y)
    (hi : y < Z - cut' A) (zH : Z ≤ 4-Real.sqrt 2) (h : |A.s| ≤ 0.73*A.c) :
    7-4*Real.sqrt 2 < clip A (y-D) + clip A (Z-y-D) := by
  unfold clip
  by_cases hs : A.s = 0
  · rw [if_pos hs,if_pos hs]
    linarith only [rtRange.1]
  rw [if_neg hs,if_neg hs]
  refine lt_of_lt_of_le ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
  rw [min_add,add_min,add_min]
  have one : 1 ≤ 1/A.c := (le_div_iff₀ u.c_pos).mpr (by simpa using u.c_le)
  exact lt_min (lt_min (by linarith only [one,rtRange.1])
    (Twin.one_cap u (y:=Z-y) (by linarith only [lo]) zH hs).2)
    (lt_min (by rw [add_comm]; exact (Twin.one_cap u hi zH hs).2) (neither_small u hs zH h y))

end Domino
