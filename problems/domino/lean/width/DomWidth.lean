import DomChord

noncomputable section
namespace Domino
open Tn5

variable {A : Sq} {Y w z δ : ℝ}

private theorem pbound (u : A.Unit) : 1 ≤ A.c+|A.s| ∧ A.c+|A.s| ≤ Real.sqrt 2 := by
  have a := u.h_lo
  have b := u.h_hi
  unfold Sq.h at a b
  unfold k at b
  constructor <;> linarith

theorem phase_sq (u : A.Unit) : 2*A.c*|A.s| = (A.c+|A.s|)^2 - 1 := by
  have e : A.c^2+|A.s|^2 = 1 := by rw [sq_abs,u.1]
  linarith

/-- A universal bound on a test segment through the square. -/
theorem width_ineq (u : A.Unit) (half : δ ≤ 1/2)
    (small : w ≤ Real.sqrt 2 - 2*δ) :
    2*δ ≤ A.c+|A.s|-2*A.c*|A.s| * w := by
  let p := A.c+|A.s|
  have h : 1 ≤ p ∧ p ≤ Real.sqrt 2 := pbound u
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have prod : 1 ≤ (p+Real.sqrt 2)*(Real.sqrt 2-2*δ) := by
    have j := mul_le_mul (show 1+Real.sqrt 2 ≤ p+Real.sqrt 2 by linarith [h.1])
      (show Real.sqrt 2-1 ≤ Real.sqrt 2-2*δ by linarith)
      (by linarith [rtRange.1]) (by linarith [h.1,rtRange.1])
    linarith
  have b := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr prod)
  rw [phase_sq u]
  change 2*δ ≤ p-(p^2-1)*w
  have h0 : 0 ≤ p^2-1 := by nlinarith [h.1]
  have h2 := mul_le_mul_of_nonneg_left small h0
  linarith only [b,e,congrArg (fun t : ℝ => t*δ) e,congrArg (fun t : ℝ => t*Real.sqrt 2) e,h2]

theorem wall_ineq (u : A.Unit) (lo : A.h ≤ z) (hi : z ≤ cut) :
    2*|D-z| ≤ A.c+|A.s|-2*A.c*|A.s| * 1 := by
  rcases le_total z D with j|j
  · rw [abs_of_nonneg (sub_nonneg.mpr j), phase_sq u]
    obtain ⟨low,up⟩ := pbound u
    have prod := mul_nonneg (sub_nonneg.mpr up)
      (show 0 ≤ Real.sqrt 2 + (A.c+|A.s|) - 2 by linarith [rtRange.1])
    unfold D
    unfold Sq.h at lo
    linarith only [prod,lo,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [abs_of_nonpos (sub_nonpos.mpr j)]
  unfold cut at hi
  exact width_ineq u (by linarith [rtRange.2]) (by linarith)

theorem wall_safe (u : A.Unit) (lo : A.h ≤ z) (hi : z ≤ cut) : |D-z| < 1/2 := by
  rw [abs_lt]
  unfold D
  constructor <;> linarith [cut_range.2,u.h_lo,rtRange.1,rtRange.2]

theorem chord_endpoints (u : A.Unit) (pos : 0 < w) (axis : A.c*w ≤ 1)
    (fit : 2*|Y-A.y| ≤ A.c+|A.s|-2*A.c*|A.s| * w) (safe : |Y-A.y| < 1/2) :
    ∃ t : ℝ, A.Has (t-w/2) Y ∧ A.Has (t+w/2) Y := by
  obtain ⟨t,h⟩ := chord u pos axis fit safe
  have hsub : Set.Ioo (t-w/2) (t+w/2) ⊆ (fun x : ℝ => (x,Y)) ⁻¹' Square A := by
    intro x hx
    exact (mem_square u.1 (x,Y)).mpr (h x hx).has
  have hc : IsClosed (Square A) := by
    have e : Square A = {p : ℝ × ℝ | |A.c*(p.1-A.x)+A.s*(p.2-A.y)| ≤ 1/2} ∩
        {p | |A.c*(p.2-A.y)-A.s*(p.1-A.x)| ≤ 1/2} := by
      ext p
      exact mem_square u.1 p
    rw [e]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hcl := closure_minimal hsub (hc.preimage (by fun_prop : Continuous (fun x : ℝ => (x,Y))))
  have hne : t-w/2 < t+w/2 := by linarith
  rw [closure_Ioo hne.ne] at hcl
  exact ⟨t, (mem_square u.1 (t-w/2,Y)).mp (hcl ⟨le_rfl,hne.le⟩),
    (mem_square u.1 (t+w/2,Y)).mp (hcl ⟨hne.le,le_rfl⟩)⟩

end Domino
