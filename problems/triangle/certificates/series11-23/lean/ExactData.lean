import ExactRoot

/-! A record denotes center (X,Y)/d and direction (c,s)/d.
All arithmetic for the test is integer arithmetic. -/
namespace EquiGrid.Witness

structure Tile where
  d : Int
  X : Root
  Y : Root
  c : Int
  s : Int

namespace Tile

def high (P : Tile) (a b : Root) : Root :=
  (((a.mul P.X).add (b.mul P.Y)).sm 2).add
    (((a.sm P.c).add (b.sm P.s)).mag.add ((b.sm P.c).add (a.sm (-P.s))).mag)

def valid (P : Tile) : Bool :=
  decide (0 < P.d ∧ P.c * P.c + P.s * P.s = P.d * P.d) &&
  (P.high ⟨0,0⟩ ⟨-1,0⟩).neg.nn &&
  (P.high ⟨0,-1⟩ ⟨1,0⟩).neg.nn &&
  (((⟨4,22⟩ : Root).sm P.d).add (P.high ⟨0,1⟩ ⟨1,0⟩).neg).nn

/-- An arbitrary signed integer normal. -/
def test (P Q : Tile) (a b : Int) : Bool :=
  decide (a ≠ 0 ∨ b ≠ 0) &&
  (((P.high (Root.ofInt a) (Root.ofInt b)).sm Q.d).add
    ((Q.high (Root.ofInt (-a)) (Root.ofInt (-b))).sm P.d)).neg.nn

/-- One octal digit encodes which of the eight oriented axes to test. -/
def normal (P Q : Tile) (k : ℕ) : Int × Int :=
  let T := if k < 4 then P else Q
  let x := if k % 4 < 2 then T.c else -T.s
  let y := if k % 4 < 2 then T.s else T.c
  if k%2=0 then (x,y) else (-x,-y)

def row (P : Tile) : List Tile → ℕ → Bool
  | [], _ => true
  | Q::L, k =>
    let z := P.normal Q (k%8)
    P.test Q z.1 z.2 && P.row L (k/8)

theorem positive {P : Tile} (v : P.valid = true) : 0 < (P.d:ℝ) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  exact_mod_cast v.1.1.1.1

theorem unit {P : Tile} (v : P.valid = true) :
    ((P.c:ℝ)/P.d)^2+((P.s:ℝ)/P.d)^2=1 := by
  have p := (positive v).ne'
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  have h : (P.c:ℝ)*P.c+P.s*P.s=(P.d:ℝ)*P.d := by exact_mod_cast v.1.1.1.2
  field_simp
  linarith

noncomputable def square (P : Tile) : Square :=
  if h : P.valid = true then
    ⟨P.X.val/P.d,P.Y.val/P.d,P.c/P.d,P.s/P.d,unit h⟩
  else rotate 0 0 0

end Tile
end EquiGrid.Witness
