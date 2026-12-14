import DomBand

/-! The sum of both middle chords, including a cut outside the inscribed disc. -/
noncomputable section
namespace Domino.Twin
open Tn5

variable {A : Sq} {y Z : ℝ}

private theorem p_bounds (u : A.Unit) : 1 ≤ A.c+|A.s| ∧ A.c+|A.s| ≤ Real.sqrt 2 := by
  have l := u.h_lo
  have h := u.h_hi
  unfold Sq.h at l h
  unfold k at h
  constructor <;> linarith

private theorem tilted (u : A.Unit) (l : 0.18*A.c < |A.s|) :
    1.161 ≤ A.c + |A.s| := by
  have e : A.c^2+|A.s|^2=1 := by rw [sq_abs,u.1]
  have b := mul_nonneg (sub_nonneg.mpr l.le)
    (show 0 ≤ A.c-0.18*|A.s| by linarith [u.2,abs_nonneg A.s])
  apply le_of_sq_le_sq _ (by linarith [(p_bounds u).1])
  linarith only [e,b]

private theorem more_tilted (u : A.Unit) (l : 0.375*A.c < |A.s|) :
    1.287 ≤ A.c + |A.s| ∧ 1.068 ≤ 1/A.c := by
  have e : A.c^2+|A.s|^2=1 := by rw [sq_abs,u.1]
  constructor
  · have b := mul_nonneg (sub_nonneg.mpr l.le)
      (show 0 ≤ A.c-0.375*|A.s| by linarith [u.2,abs_nonneg A.s])
    apply le_of_sq_le_sq _ (by linarith [(p_bounds u).1])
    linarith only [e,b]
  apply (le_div_iff₀ u.c_pos).mpr
  apply le_of_sq_le_sq _ (by norm_num)
  have b := mul_nonneg (sub_nonneg.mpr l.le)
    (show 0 ≤ |A.s|+0.375*A.c by linarith [u.c_nonneg,abs_nonneg A.s])
  linarith only [e,b]

theorem one_cap (u : A.Unit) (hi : y < Z-cut' A)
    (zH : Z ≤ 4-Real.sqrt 2) (hs : A.s ≠ 0) :
    6*Real.sqrt 2-2-2*Z ≤ 1/A.c + (A.c+|A.s|-2*(y-D))/(2*A.c*|A.s|) ∧
    7-4*Real.sqrt 2 < 1/A.c + (A.c+|A.s|-2*(y-D))/(2*A.c*|A.s|) := by
  have pos : 0 < 2*A.c*|A.s| := mul_pos (mul_pos (by norm_num) u.c_pos) (abs_pos.mpr hs)
  have one : 1 ≤ 1/A.c := (le_div_iff₀ u.c_pos).mpr (by simpa using u.c_le)
  by_cases t : |A.s| ≤ 0.18*A.c
  · rw [cut',if_pos t] at hi
    have e : Real.sqrt 2 - 2*(y-D) ≤ (A.c+|A.s|-2*(y-D))/(2*A.c*|A.s|) := by
      apply (le_div_iff₀ pos).mpr
      have b := width_ineq u (δ:=y-D) (by unfold D; linarith only [hi,zH]) le_rfl
      linarith only [b]
    unfold D at e ⊢
    constructor <;> linarith only [one,e,hi,zH,rtRange.1,rtRange.2]
  have p := (p_bounds u).2
  have p' : 0 ≤ 1.415-(A.c+|A.s|) := by linarith [rtRange.2]
  have ph : 0 ≤ 1-((A.c+|A.s|)^2-1) := by
    have a := mul_nonneg (sub_nonneg.mpr p)
      (show 0 ≤ Real.sqrt 2+(A.c+|A.s|) by linarith [(p_bounds u).1,rtRange.1])
    linarith only [a,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have adjust := mul_nonneg (sub_nonneg.mpr zH) ph
  rw [cut',if_neg t] at hi
  by_cases b : |A.s| ≤ 0.375*A.c
  · rw [if_pos b] at hi
    have l := tilted u (lt_of_not_ge t)
    have box := mul_nonneg (sub_nonneg.mpr l) p'
    have a : 0.344+2*(4-Real.sqrt 2-Z) ≤
        (A.c+|A.s|-2*(y-D))/(2*A.c*|A.s|) := by
      apply (le_div_iff₀ pos).mpr
      rw [phase_sq u]
      unfold D
      linarith only [adjust,box,l,hi,rtRange.1]
    constructor <;> linarith only [one,a,rtRange.1,rtRange.2,zH]
  rw [if_neg b] at hi
  obtain ⟨l,m⟩ := more_tilted u (lt_of_not_ge b)
  have box := mul_nonneg (sub_nonneg.mpr l) p'
  have a : 0.280+2*(4-Real.sqrt 2-Z) ≤
      (A.c+|A.s|-2*(y-D))/(2*A.c*|A.s|) := by
    apply (le_div_iff₀ pos).mpr
    rw [phase_sq u]
    unfold cut D at hi
    unfold D
    linarith only [adjust,box,l,hi,rtRange.1]
  constructor <;> linarith only [m,a,rtRange.1,rtRange.2,zH]

end Domino.Twin
