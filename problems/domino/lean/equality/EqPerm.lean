import EqBounds
import EqActual
import EqFree

/-! Transporting a classification of closed squares through relabelling and scaling. -/
noncomputable section
namespace Domino.Equal
open Independent101 Set
variable {ι κ : Type} {W Z a : ℝ} {f : ι → Tile} {g : κ → Tile}

theorem index_bijective [Fintype ι] [Fintype κ] (c : Fintype.card κ = Fintype.card ι)
    (p : Placed 1 W Z g) (e : κ → ι) (h : ∀ i, Wheel.square 1 (f (e i)) = Wheel.square 1 (g i)) :
    Function.Bijective e := by
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  refine ⟨?_,c⟩
  intro i j eq
  by_contra ne
  have dis := p.2 i j ne
  have same : Wheel.square 1 (g i) = Wheel.square 1 (g j) := by rw [← h i,← h j,eq]
  rw [← same] at dis
  let x := center (g i)
  have m : (x.x,x.y) ∈ interior (Wheel.square 1 (g i)) := by
    rw [Wheel.unit_square,tile_eq,Tn5.mem_interior (unit_center (g i))]
    norm_num [Tn5.Sq.Inn,x]
  exact Set.disjoint_left.mp dis m m

theorem transfer (p : Placed a W Z g) (e : κ ≃ ι)
    (h : ∀ i, Wheel.square a (f (e i)) = Wheel.square a (g i)) : Placed a W Z f := by
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [h]
    exact p.1 i
  intro i j n
  obtain ⟨l,rfl⟩ := e.surjective i
  obtain ⟨r,rfl⟩ := e.surjective j
  rw [h,h]
  exact p.2 _ _ (fun q => n (congrArg e q))

theorem scaled_eq (ha : 0<a) (A B : Tile)
    (e : Wheel.square 1 (Wheel.dilate a⁻¹ A) = Wheel.square 1 B) :
    Wheel.square a A = Wheel.square a (Wheel.dilate a B) := by
  have h : Wheel.dilate a (Wheel.dilate a⁻¹ A) = A := by
    cases A
    simp only [Wheel.dilate,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  have sc (t : Tile) : Wheel.square a (Wheel.dilate a t) =
      (Homeomorph.smulOfNeZero a ha.ne') '' Wheel.square 1 t := by
    simpa only [mul_one] using Wheel.scale_square (a:=1) ha t
  rw [sc,←e,←sc,h]

end Domino.Equal
