import DomModel

/-! The two aligned rows are a common upper construction. -/
noncomputable section
namespace Domino
open Set Independent101
variable {m n : ℕ} {a W Z : ℝ}

def gridTile (i : Fin m × Bool) : Tile := ⟨i.1.val, if i.2 then 1 else 0,0⟩

private theorem grid_open {i : Fin m × Bool} {p : ℝ × ℝ}
    (hp : p ∈ interior (Wheel.square 1 (gridTile i))) :
    (i.1.val:ℝ) < p.1 ∧ p.1 < i.1.val+1 ∧
      (if i.2 then (1:ℝ) else 0) < p.2 ∧ p.2 < (if i.2 then (1:ℝ) else 0)+1 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Wheel.open_point hp
  simp only [Wheel.point,gridTile,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,sub_zero,add_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hu.1,hu.2,hv.1,hv.2]

private theorem grid_placed (m : ℕ) : Placed 1 m 2 (@gridTile m) := by
  constructor
  · rintro i p ⟨u,v,hu,hv,rfl⟩
    have k : (i.1.val:ℝ)+1 ≤ m := by exact_mod_cast i.1.isLt
    have g : 0 ≤ (i.1.val:ℝ) := by positivity
    simp only [Box,mem_setOf_eq,Wheel.point,gridTile,Real.cos_zero,Real.sin_zero,
      mul_one,mul_zero,sub_zero,add_zero]
    split_ifs <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith [hu.1,hu.2,hv.1,hv.2]
  intro i j ne
  rw [disjoint_left]
  rintro p hp hq
  obtain ⟨a,b,c,d⟩ := grid_open hp
  obtain ⟨e,f,g,h⟩ := grid_open hq
  rcases lt_trichotomy i.1.val j.1.val with s|s|s
  · have t : (i.1.val:ℝ)+1 ≤ j.1.val := by exact_mod_cast s
    linarith
  · have hz : i.2 ≠ j.2 := fun z => ne (Prod.ext (Fin.ext s) z)
    cases h1 : i.2 <;> cases h2 : j.2 <;>
      simp only [h1,h2,Bool.false_eq_true,↓reduceIte] at hz c d g h <;>
      first | contradiction | linarith
  have t : (j.1.val:ℝ)+1 ≤ i.1.val := by exact_mod_cast s
  linarith

theorem grid (hn : n ≤ 2*m) (hw : (m:ℝ) ≤ W) (hz : 2 ≤ Z) : Fits n 1 W Z := by
  have size : Fintype.card (Fin m × Bool) = 2*m := by simp [Nat.mul_comm]
  let f := (Fintype.equivFinOfCardEq size).symm
  let g := f ∘ Fin.castLE hn
  have inj : Function.Injective g := f.injective.comp (Fin.castLE_injective hn)
  have h := grid_placed m
  have base : Fits n 1 m 2 :=
    ⟨gridTile ∘ g,fun i => h.1 (g i),fun i j d => h.2 (g i) (g j) (inj.ne d)⟩
  exact base.larger hw hz
end Domino
