import DomPotentialBase
import Tn5.Mirror

/-! Within a half strip there are no ties in the ordering of the centers.
After normalizing the horizontal coefficient, any separating normal
is represented by one unrestricted real slope. -/
noncomputable section
namespace Domino
open Tn5

variable {A B : Sq}

theorem order_strict (u : A.Unit) (v : B.Unit) (sep : Sep A B)
    (dif : |B.y-A.y| < 1) (le : A.x ≤ B.x) : A.x < B.x := by
  apply lt_of_le_of_ne le
  intro bad
  have d := sep.dist_sq u v
  rw [bad,sub_self] at d
  nlinarith [abs_lt.mp dif]

theorem slope (u : A.Unit) (v : B.Unit) (sep : Sep A B)
    (dif : |B.y-A.y| < 1) (le : A.x ≤ B.x) : ∃ t : ℝ, Along A B 1 t := by
  obtain ⟨i,j,axis,ss⟩ := sep
  have norm := axis.elim (fun r => r.norm u) (fun r => r.norm v)
  have bd : |j| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg i]
  have yy : j*(B.y-A.y)<1 := by
    calc
      _ ≤ |j*(B.y-A.y)| := le_abs_self _
      _ = |j| * |B.y-A.y| := abs_mul _ _
      _ ≤ 1*|B.y-A.y| := mul_le_mul_of_nonneg_right bd (abs_nonneg _)
      _ < 1 := by linarith
  have pos : 0 < i := by
    by_contra! no
    linarith only [ss.one u v norm,yy,
      mul_nonpos_of_nonpos_of_nonneg no (sub_nonneg.mpr le)]
  have w := ss.scale (inv_pos.mpr pos).le
  rw [inv_mul_cancel₀ pos.ne'] at w
  exact ⟨_,w⟩

end Domino
