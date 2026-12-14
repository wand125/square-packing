import DomBase

noncomputable section
namespace Domino
open Tn5

def Cpot : ℝ := 3 - 2 * Real.sqrt 2

def Fpot (u : ℝ) : ℝ :=
  if u ≤ 0 then min (141 * (-u) / 400) (min (9 * (-u) / 40 + 17 / 400) Cpot)
  else if u ≤ 3 then 0 else -Cpot

theorem Cpot_range : 0.1715 < Cpot ∧ Cpot < 0.1716 := by
  unfold Cpot
  constructor <;> linarith [rtRange.1, rtRange.2]

theorem Fpot_zero : Fpot 0 = 0 := by
  have h : 0 ≤ Cpot := by linarith [Cpot_range.1]
  norm_num [Fpot]
  exact h

def RowPotential : Prop :=
  ∀ {A : Sq}, A.Unit → A.h ≤ A.y → A.y ≤ cut →
    ∀ v u : ℝ, 1 + Fpot u - Fpot v ≤ A.w 1 v + A.w 1 u + (u-v)*(A.y-1)

end Domino
