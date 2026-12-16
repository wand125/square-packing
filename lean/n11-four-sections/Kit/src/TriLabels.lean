import TriPoints
import SingleMirror

noncomputable section
namespace S11.Tri.Local
open Tn5 Domino Domino.Eleven Domino.Eleven.Mark
open Trial

open Single (Allowed weight Present)
variable {z q : Label}

/-- The orientation puts the unused mark at 11, 8, 0, 3 or 7 respectively. -/
def row (z : Label) : Fin 5 :=
  if z=(0,0) then 2 else if z=(0,3) then 3 else if z=(1,3) then 4
  else if z=(2,3) then 0 else 1

/-- The bits used by the integer test also determine the representative mark. -/
def tag (r : Fin 5) (i : Nat) : Nat := if (bits i 0).testBit r.val then 0 else 1
def markOf (j : Nat) : Label :=
  (⟨j/4%3, Nat.mod_lt _ (by decide)⟩,⟨j%4, Nat.mod_lt _ (by decide)⟩)
def slot (r : Fin 5) (i : Nat) := markOf (pointID i (tag r i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem linked (r : Fin 5) {i j : Nat} (a : active 2 i) (b : active 2 j) :
    compatible i (tag r i) j (tag r j) ∧ (slot r i=slot r j → i=j) :=
  (by decide : ∀ r : Fin 5, ∀ i j : Fin 12, i.val≠8 → j.val≠8 →
    (bits i.val (tag r i.val) &&& bits j.val (tag r j.val)) ≠ 0 ∧
      (slot r i.val=slot r j.val → i.val=j.val)) r ⟨i,a.1⟩ ⟨j,b.1⟩ a.2 b.2

/-- If the holder of 11 also has the unused mark 8, use 8 in that slot.
    The bijection of squares to slots is defined before this change. -/
def chosen (z q : Label) := row (if z=(2,0) ∧ q=(2,3) then q else z)

abbrev Correct (z q : Label) (i : Nat) : Prop :=
  let m := slot (row z) i
  let t := tag (chosen z q) i
  let k := pointID i t
  m≠z ∧ t<countTag i ∧ (i=7 ∧ t=0 → m=(1,3)) ∧
    (Bridge.key (markOf k)=k ∧ Present z q m (markOf k)) ∧
    ∀ j ∈ forbidden i t, Bridge.key (markOf j)=j ∧ ¬Present z q m (markOf j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem info (u : Allowed z q) (v : weight z ≤ weight q) {i : Nat} (h : active 2 i) :
    Correct z q i :=
  (by decide : ∀ z q : Label, Allowed z q → weight z ≤ weight q →
    ∀ i : Fin 12, i.val≠8 → Correct z q i.val) z q u v ⟨i,h.1⟩ h.2

end S11.Tri.Local
