import DomRow

noncomputable section
namespace Domino.Equality
open Tn5 Domino.Row

/-- At an upright tile the incoming line must be vertical. If the outgoing
    line has positive slope parameter then the tile touches the floor. -/
theorem axis_exact {A : Sq} {u v : ℝ} (ha : A.Unit) (hs : A.s = 0)
    (hy : A.h ≤ A.y) (ht : A.y ≤ cut) (hv : 0 ≤ v)
    (eq : 1+Fpot u-Fpot v = A.w 1 v+A.w 1 u+(u-v)*(A.y-1)) :
    v = 0 ∧ 0 ≤ u ∧ (0 < u → A.y = 1/2) := by
  have h := ha.h_lo.trans hy
  have k : A.c = 1 := by nlinarith [ha.c_nonneg,ha.1]
  simp only [Sq.w,hs,k,zero_mul,add_zero,one_mul,sub_zero,abs_one,abs_of_nonneg hv] at eq
  have margin : 0 ≤ 1.122-A.y := by linarith [cut_range.2]
  have im : 0 < v → -Fpot v < v/2-v*(A.y-1) := by
    intro h₀
    have hk := mul_nonneg hv margin
    rcases le_or_gt v 3 with ht'|ht'
    · rw [Fp hv ht']
      linarith only [hk,h₀]
    rw [Ft ht']
    linarith only [hk,ht',Cpot_range.2]
  have inc : -Fpot v ≤ v/2-v*(A.y-1) := by
    rcases hv.eq_or_lt with he|he
    · rw [← he,Fpot_zero]
      linarith
    exact (im he).le
  have hu : 0 ≤ u := by
    by_contra! hn
    have hb := Fn (m := -u) (by linarith)
    rw [neg_neg] at hb
    rw [hb,abs_of_neg hn] at eq
    linarith only [inc,eq,Bfirst (-u),hn,mul_nonpos_of_nonpos_of_nonneg hn.le margin]
  rw [abs_of_nonneg hu] at eq
  have pos := Fp_le hu
  have ev : v = 0 := by
    by_contra hn
    linarith only [im (lt_of_le_of_ne hv (Ne.symm hn)),eq,pos,mul_nonneg hu (sub_nonneg.mpr h)]
  refine ⟨ev,hu,fun hp => le_antisymm ?_ h⟩
  by_contra! hy'
  linarith only [inc,eq,pos,mul_pos hp (sub_pos.mpr hy')]

end Domino.Equality
