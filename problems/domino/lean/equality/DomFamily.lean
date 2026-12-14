import DomBase
noncomputable section
namespace Domino
open Tn5
structure Family {ι : Type} (W Z : ℝ) (S : ι → Sq) : Prop where
  unit : ∀ i, (S i).Unit
  inside : ∀ i, (S i).h ≤ (S i).x ∧ (S i).x + (S i).h ≤ W ∧
    (S i).h ≤ (S i).y ∧ (S i).y + (S i).h ≤ Z
  sep : ∀ i j, i ≠ j → Sep (S i) (S j)

variable {ι : Type} [Fintype ι]
def lowerSet (S : ι → Sq) (a : ℝ) := Finset.univ.filter (fun i => (S i).y ≤ a)
def upperSet (S : ι → Sq) (b : ℝ) := Finset.univ.filter (fun i => b ≤ (S i).y)
def middleSet (S : ι → Sq) (a b : ℝ) := Finset.univ.filter (fun i => a < (S i).y ∧ (S i).y < b)
end Domino
