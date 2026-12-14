import DomExtraSupport
import DomPotentialBase

/-! Row bound above the old uniform cut, for shallow angles. -/
noncomputable section
namespace Domino
open Tn5

private theorem margins : Extra.Margins Fpot := by
  constructor
  · intro x hx
    rcases hx.eq_or_lt with e|e
    · rw [← e,Fpot_zero]
    unfold Fpot
    rw [if_neg (not_le.mpr e)]
    split <;> linarith only [Cpot_range.1]
  · intro x hx h
    rcases hx.eq_or_lt with e|e
    · rw [← e,Fpot_zero]
    unfold Fpot
    rw [if_neg (not_le.mpr e)]
    split <;> linarith
  · intro x h
    unfold Fpot
    split_ifs <;> linarith [Cpot_range.2]
  · intro x h
    rw [Fpot,if_pos h]
    exact le_trans (min_le_left _ _) (by linarith)
  · intro x h
    rw [Fpot,if_pos h]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  intro x p hp ht h
  rw [Fpot,if_pos (show x ≤ 0 by linarith)]
  exact le_min (by linarith) (le_min (by linarith) (by linarith [Cpot_range.1]))

theorem extra_row {A : Sq} (u : A.Unit) (lo : cut < A.y) (z : A.y ≤ cut' A)
    (v t : ℝ) : 1 + Fpot t - Fpot v ≤ A.w 1 v + A.w 1 t + (t-v)*(A.y-1) :=
  Extra.bound margins u lo z v t

end Domino
