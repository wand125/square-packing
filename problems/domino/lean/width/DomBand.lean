import DomWidth

noncomputable section
namespace Domino
open Tn5

def cut' (A : Sq) : ℝ :=
  if |A.s| ≤ 0.18*A.c then 4-2*Real.sqrt 2
  else if |A.s| ≤ 0.375*A.c then 1.152 else cut

def clip (A : Sq) (b : ℝ) : ℝ :=
  if A.s = 0 then 1
  else max 0 (min (1/A.c) ((A.c+|A.s|-2*b)/(2*A.c*|A.s|)))

theorem cut'_bounds (A : Sq) : cut ≤ cut' A ∧ cut' A ≤ 4-2*Real.sqrt 2 := by
  unfold cut'
  split_ifs <;> constructor <;> linarith [rtRange.1,rtRange.2,cut_range.2]

theorem cut'_gap (A : Sq) {Z : ℝ} (hz : 1+Real.sqrt 2 ≤ Z) :
    cut' A < Z - cut' A := by
  linarith only [rtRange.1,hz,(cut'_bounds A).2]

end Domino
