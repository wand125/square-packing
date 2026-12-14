import DomBand
import DomFamily

noncomputable section
namespace Domino
open Tn5
variable {ι : Type} [Fintype ι]

def nearFloor (S : ι → Sq) := Finset.univ.filter (fun i => (S i).y ≤ cut' (S i))
def nearCeil (S : ι → Sq) (Z : ℝ) := Finset.univ.filter (fun i => Z-cut' (S i) ≤ (S i).y)
def betweenRows (S : ι → Sq) (Z : ℝ) := Finset.univ.filter
  (fun i => cut' (S i) < (S i).y ∧ (S i).y < Z-cut' (S i))

def TwinBound : Prop :=
  ∀ {A : Sq} {Z y : ℝ}, A.Unit → cut' A < y → y < Z - cut' A →
    Z ≤ 4-Real.sqrt 2 → 6*Real.sqrt 2-2-2*Z ≤ clip A (y-D) + clip A (Z-y-D)

def TwinSmall : Prop :=
  ∀ {A : Sq} {Z y : ℝ}, A.Unit → cut' A < y → y < Z - cut' A →
    Z ≤ 4-Real.sqrt 2 → |A.s| ≤ 0.73*A.c →
    7-4*Real.sqrt 2 < clip A (y-D) + clip A (Z-y-D)

def TwinSteep : Prop :=
  ∀ {A : Sq} {Z y : ℝ}, A.Unit → cut' A < y → y < Z - cut' A →
    Z ≤ 4-Real.sqrt 2 → 0.73*A.c < |A.s| →
    A.c < 0.808 ∧ 0.952 < 2*A.c*|A.s| ∧
    2*A.c*|A.s| *clip A (y-D) = A.c+|A.s|-2*(y-D) ∧
    2*A.c*|A.s| *clip A (Z-y-D) = A.c+|A.s|-2*(Z-y-D)
end Domino
