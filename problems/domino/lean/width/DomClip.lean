import DomBand

noncomputable section
namespace Domino
open Tn5
variable {A : Sq} {Y z Z w : ℝ}

private theorem chord_if (u : A.Unit) (pos : 0 < w) (axis : A.c*w ≤ 1)
    (fit : 2*|Y-A.y| ≤ A.c+|A.s|-2*A.c*|A.s| *w) (safe : A.s = 0 → |Y-A.y| < 1/2) :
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
    simpa only [cc,z,one_mul,zero_mul,sub_zero] using safe z
  rw [show A.c*(Y-A.y)-A.s*(x-A.x)=A.c*(Y-A.y)-A.s*t+(-A.s)*(x-A.x-t) by ring]
  exact axis_strict (by rwa [abs_neg]) (neg_ne_zero.mpr z) i


theorem clip_nonneg (A : Sq) (b : ℝ) : 0 ≤ clip A b := by
  unfold clip
  split_ifs
  · exact zero_le_one
  exact le_max_left _ _

theorem wall_long (u : A.Unit) (lo : A.h ≤ z) (hi : z ≤ cut' A) :
    2*|D-z| ≤ A.c+|A.s|-2*A.c*|A.s| * 1 := by
  rcases le_or_gt z cut with h|h
  · exact wall_ineq u lo h
  have b := hi.trans (cut'_bounds A).2
  have q : |A.s| ≤ 0.375*A.c := by
    unfold cut' at hi
    split_ifs at hi with a b
    · linarith [u.c_pos]
    · exact b
    linarith
  have bound : A.c+|A.s| ≤ 1.31 := by
    rcases le_or_gt A.c 0.95 with h|h
    · linarith
    have h2 : |A.s| < 0.32 := by nlinarith only [u.1,sq_abs A.s,h,abs_nonneg A.s]
    have e : (A.c+|A.s|)^2=1+2*A.c*|A.s| := by linarith [phase_sq u]
    nlinarith only [e,h2,mul_le_mul_of_nonneg_right u.c_le (abs_nonneg A.s)]

  have dn : 1 ≤ A.c+|A.s| := by have e := u.h_lo;unfold Sq.h at e;linarith
  rw [abs_of_nonpos (show D-z ≤ 0 by unfold D;linarith [rtRange.2,cut_range.1]),phase_sq u]
  have k := mul_nonneg (sub_nonneg.mpr bound) (show 0 ≤ A.c+|A.s|+0.31 by linarith)
  unfold D
  linarith only [k,b,rtRange.1]

theorem clip_chord (u : A.Unit) (lo : cut' A < z) (hi : z < Z-cut' A)
    (r : Z ≤ 4-Real.sqrt 2) (e : |Y-A.y| = |D-z|) :
    ∃ t : ℝ, ∀ x ∈ Set.Ioo (t-clip A (z-D)/2) (t+clip A (z-D)/2), A.Inn x Y := by
  have hz : |Y-A.y| = z-D := by
    rw [e, abs_of_nonpos (show D-z ≤ 0 by
      unfold D; linarith [cut_range.1, (cut'_bounds A).1,rtRange.2])]
    ring
  have safe (hs : A.s=0) : |Y-A.y| < 1/2 := by
    have a : cut' A = 4-2*Real.sqrt 2 := by
      unfold cut'
      rw [if_pos (show |A.s| ≤ 0.18*A.c by rw [hs,abs_zero];linarith [u.c_pos])]
    unfold D at hz
    linarith
  rcases lt_or_eq_of_le (clip_nonneg A (z-D)) with pos|zero
  · apply chord_if u pos _ _ safe
    · by_cases h : A.s=0
      · simpa [clip,h] using u.c_le
      have b : clip A (z-D) ≤ 1/A.c := by
        unfold clip
        rw [if_neg h]
        exact max_le (div_nonneg zero_le_one u.c_nonneg) (min_le_left _ _)
      exact (mul_comm _ _).trans_le ((le_div_iff₀ u.c_pos).mp b)
    rw [hz]
    by_cases h : A.s=0
    · have ca : A.c=1 := by nlinarith [u.c_pos,u.1]
      rw [ca,h,abs_zero]
      linarith only [safe h,hz]
    have cmp : clip A (z-D) ≤ (A.c+|A.s|-2*(z-D))/(2*A.c*|A.s|) := by
      unfold clip at pos ⊢
      rw [if_neg h] at pos ⊢
      rw [max_eq_right (lt_of_not_ge (fun bad => (max_eq_left bad).symm.not_lt pos)).le]
      exact min_le_right _ _
    have p : 0 < 2*A.c*|A.s| := mul_pos (by linarith [u.c_pos]) (abs_pos.mpr h)
    linarith only [(le_div_iff₀ p).mp cmp]
  exact ⟨0,fun x h => by exfalso; linarith [h.1,h.2]⟩
end Domino
