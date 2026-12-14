import Tn5.Separation

noncomputable section
namespace Domino
open Tn5

def H : ℝ := 2 + Real.sqrt 2 / 3
def D : ℝ := Real.sqrt 2 - 1 / 2
def cut : ℝ := D + (Real.sqrt 2 - 1) / 2

theorem rtRange : 1.41421 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem cut_range : 1.121 < cut ∧ cut < 1.122 := by
  unfold cut D
  constructor <;> linarith [rtRange.1,rtRange.2]

end Domino
