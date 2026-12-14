import EqRowAxis
import EqRowMixed

noncomputable section
namespace Domino.Equality
open Tn5 Domino.Row

private theorem diag_of_break {A : Sq} {p r q : ℝ} (ha : A.Unit)
    (P : Profile (A.w 1) A.h p r q) (he : p = 1) : |A.s| = A.c := by
  subst p
  have hw : 2*A.h = r := by
    apply mul_left_cancel₀ P.hr.ne'
    linarith only [P.hw,P.he]
  unfold Sq.h at hw
  have e : A.c+|A.s| = r := by linarith
  have k := P.he
  rw [← e] at k
  nlinarith [sq_abs A.s,ha.1]

/-- With a nonnegative incoming parameter, strictness fails on rotated
    tiles only at the upper cutoff, and only for a diagonal square. -/
theorem rotated_strict {A : Sq} {u v : ℝ} (ha : A.Unit) (hn : A.s ≠ 0)
    (hy : A.h ≤ A.y) (ht : A.y ≤ cut) (hv : 0 ≤ v)
    (noY : A.y = cut → |A.s| ≠ A.c) :
    1+Fpot u-Fpot v < A.w 1 v+A.w 1 u+(u-v)*(A.y-1) := by
  obtain ⟨⟨p,r,q,P⟩,⟨a,b,c,R⟩⟩ := profiles ha hn
  rcases le_or_gt v u with h|h
  · linarith only [P.pos_first_lt u,P.pos_second v hv,Fanti h,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
  rcases ht.eq_or_lt with he|he
  case inr =>
    have a' := high_row ha hn h.le
    unfold δ at a'
    linarith only [a',mul_pos (sub_pos.mpr h) (sub_pos.mpr he)]
  rw [he]
  change 1+Fpot u-Fpot v < A.w 1 v+A.w 1 u+(u-v)*δ
  rcases le_or_gt v 3 with hk|hk
  case inr => exact steep_lt ha hk
  rw [Fp hv hk]
  rcases le_or_gt 0 u with hu|hu
  · have hd := sub_pos.mpr h
    have hp : 0 < B (v-u) :=
      lt_min (by positivity) (lt_min (by positivity) Cpos)
    rw [Fp hu (h.le.trans hk)]
    linarith only [P.same hu h.le,hp]
  have hp : p ≠ 1 := fun e => noY he (diag_of_break ha P e)
  have hs := Fn (m := -u) (by linarith)
  rw [neg_neg] at hs
  rw [hs]
  have hm := neg_pos.mpr hu
  have hh := R.from_zero_lt hm
  have g := P.high_mixed_lt hp hv hm hh
  rw [neg_neg] at g
  linarith only [g]

/-- Equality propagates from the outer vertical wall toward the middle.
    Each tile is upright. A positive exit forces contact with the floor. -/
theorem row_exact {A : Sq} {u v : ℝ} (ha : A.Unit)
    (hy : A.h ≤ A.y) (ht : A.y ≤ cut) (hv : 0 ≤ v)
    (noY : A.y = cut → |A.s| ≠ A.c)
    (eq : 1+Fpot u-Fpot v = A.w 1 v+A.w 1 u+(u-v)*(A.y-1)) :
    A.s = 0 ∧ v = 0 ∧ 0 ≤ u ∧ (0 < u → A.y = 1/2) := by
  by_cases hs : A.s = 0
  · exact ⟨hs,axis_exact ha hs hy ht hv eq⟩
  exact False.elim ((rotated_strict ha hs hy ht hv noY).ne eq)

#print axioms row_exact
end Domino.Equality
