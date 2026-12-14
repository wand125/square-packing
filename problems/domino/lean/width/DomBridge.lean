import DomRect
import DomRow
import DomExtra
import DomTwin

noncomputable section
namespace Domino
open Tn5

theorem row_wide : RowWide := by
  intro A u lo hi v w
  rcases le_or_gt A.y cut with b|b
  · exact row u lo b v w
  exact extra_row u b hi v w

theorem twin_bound : TwinBound := by
  intro A Z y u lo hi z
  exact twin u lo hi z

end Domino
