import D4Angle
import Sqpack.Rect4

/-! The sharp domino constant for four free unit squares, using
Evan Daniel's rectangle lower and upper theorems, under the MIT licence.
The cubic and the proposed configuration were already recorded in
wand125/square-packing, problems/domino/certificates/n4/PROOF.md. -/
noncomputable section
namespace DominoFour
open SquarePacking

theorem Root.packing {r : ℝ} (h : Root r) : RectPacks 4 (2*V r) (V r) := by
  obtain ⟨a,b,e⟩ := trig h.range.1 h.range.2
  exact rect4_friedman a b e h.vrange.2 h.angle_upper (by linarith only [h.vrange.2])

theorem Root.lower {H r : ℝ} (h : Root r) (pack : RectPacks 4 (2*H) H) : V r ≤ H := by
  rcases lt_or_ge H 2 with l|l
  · rcases rect4_lower pack l with t|⟨C,S,c,s,e,g⟩
    · linarith only [l,t]
    · exact h.angle_lower c s e g
  · exact h.vrange.2.le.trans l

theorem Root.domino {r : ℝ} (h : Root r) :
    IsLeast {L : ℝ | RectPacks 4 (2*L) L} (V r) :=
  ⟨h.packing,fun _ f => h.lower f⟩

/-- Largest real root and optimal packing, with no geometric hypotheses. -/
theorem dn4 :
    ∃ v : ℝ, IsGreatest {x : ℝ | 5*x^3+8*x^2-32*x-4=0} v ∧
      IsLeast {L : ℝ | RectPacks 4 (2*L) L} v ∧
      1930283306714/10^12 < v ∧ v < 1930283306715/10^12 := by
  obtain ⟨r,h⟩ := exists_root
  exact ⟨V r,h.greatest,h.domino,h.enclosure⟩

end DominoFour
