import DomBand

/-! Middle squares close to a diagonal have two genuine slant chords. -/
noncomputable section
namespace Domino
open Tn5

theorem steep_clip {A : Sq} {Z y : ℝ} (u : A.Unit) (lo : cut' A < y)
    (hi : y < Z - cut' A) (zH : Z ≤ 4-Real.sqrt 2) (h : 0.73*A.c < |A.s|) :
    A.c < 0.808 ∧ 0.952 < 2*A.c*|A.s| ∧
    2*A.c*|A.s| * clip A (y-D) = A.c+|A.s|-2*(y-D) ∧
    2*A.c*|A.s| * clip A (Z-y-D) = A.c+|A.s|-2*(Z-y-D) := by
  have e : A.c^2 + |A.s|^2 = 1 := by rw [sq_abs,u.1]
  have cs := u.c_pos
  have s : 0 < |A.s| := by linarith only [cs,h]
  have c : A.c < 0.808 := by
    have b := mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ |A.s|+0.73*A.c by linarith)
    by_contra! bad
    linarith only [e,b,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.808) bad]
  have ps : 0.952 < 2*A.c*|A.s| := by
    have b := mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ A.c-0.73*|A.s| by linarith [u.2])
    linarith only [e,b]
  have p : 1.39 < A.c+|A.s| := by
    rw [phase_sq u] at ps
    by_contra! bad
    linarith only [ps, mul_self_le_mul_self (show 0 ≤ A.c+|A.s| by linarith) bad]
  have hclip {x : ℝ} (l : cut' A < x) (r : x < Z-cut' A) :
      2*A.c*|A.s| * clip A (x-D) = A.c+|A.s|-2*(x-D) := by
    have half : 0 < 2*A.c*|A.s| := by linarith only [ps]
    have box : 0.20 < x-D ∧ x-D < 0.56 := by
      have m := (cut'_bounds A).1
      unfold D
      constructor <;> linarith only [cut_range.1,m,l,r,zH,rtRange.1,rtRange.2]
    have good : 0 < A.c+|A.s|-2*(x-D) := by linarith only [box.2,p]
    have slope : (A.c+|A.s|-2*(x-D))/(2*A.c*|A.s|) ≤ 1/A.c := by
      apply (div_le_div_iff₀ half cs).mpr
      have b := mul_nonneg cs.le (show 0 ≤ 2*(x-D)+|A.s|-A.c by
        linarith only [box.1,c,h])
      linarith only [b]
    unfold clip
    rw [if_neg (abs_pos.mp s),min_eq_right slope,max_eq_right (div_pos good half).le]
    exact mul_div_cancel₀ _ half.ne'
  exact ⟨c,ps,hclip lo hi,hclip (by linarith only [hi]) (by linarith only [lo])⟩

end Domino
