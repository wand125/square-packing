import EqFree

/-! Identify the *closed sets*, ignoring the choice of the first corner
    and the sign of a diagonal. -/
noncomputable section
namespace Domino.Free
open Domino.Build Independent101 Tn5
variable {m k : ℕ} {Z : ℝ} {a b : Fin m → ℝ} {t : Tile} {A : Sq}

private theorem square_of_frame (e : Frame (center t) A) (n : A.c^2+A.s^2=1) :
    Wheel.square 1 t = Square A := by
  rw [Wheel.unit_square,tile_eq]
  ext p
  rw [mem_square (unit_center t),mem_square n]
  exact (e.has _ _).symm

private theorem same_frame {u : Tile} (e : Frame (center t) A) (n : A.c^2+A.s^2=1)
    (x : A.x = (center u).x) (y : A.y = (center u).y)
    (c : A.c = (center u).c) (s : A.s = (center u).s) :
    Wheel.square 1 t = Wheel.square 1 u := by
  rw [square_of_frame e n,Wheel.unit_square,tile_eq]
  ext p
  rw [mem_square n,mem_square (unit_center u)]
  simp only [Sq.Has,x,y,c,s]

theorem same_brick {i : Wall m} (e : Frame (center t) A) (ha : A.Unit)
    (s : A.s=0) (x : A.x = column Z k i.1+1/2) (y : A.y = bottom Z a b i+1/2) :
    Wheel.square 1 t = Wheel.square 1 (tiles Z k a b (Sum.inl i)) := by
  obtain ⟨x',y',z⟩ := brick_center Z k a b i
  apply same_frame e ha.1 (x.trans x'.symm) (y.trans y'.symm)
  · have c : A.c=1 := by nlinarith [ha.c_nonneg,ha.1]
    change A.c = Real.cos _
    rw [z,Real.cos_zero,c]
  change A.s = Real.sin _
  rw [z,Real.sin_zero,s]

theorem same_diamond (e : Frame (center t) A) (ha : A.Unit)
    (c : A.c = Real.sqrt 2/2) (s : |A.s| = Real.sqrt 2/2)
    (x : A.x=k+gap Z/2) (y : A.y=Z/2) :
    Wheel.square 1 t = Wheel.square 1 (tiles Z k a b (Sum.inr ())) := by
  obtain ⟨x',y',z⟩ := diamond_center Z k a b
  let u := tiles Z k a b (Sum.inr ())
  have eu : (center u).c = Real.sqrt 2/2 := by
    change Real.cos _ = _
    rw [z,Real.cos_pi_div_four]
  have du : (center u).s = Real.sqrt 2/2 := by
    change Real.sin _ = _
    rw [z,Real.sin_pi_div_four]
  rcases le_or_gt 0 A.s with h|h
  · rw [abs_of_nonneg h] at s
    exact same_frame e ha.1 (x.trans x'.symm) (y.trans y'.symm) (c.trans eu.symm) (s.trans du.symm)
  rw [abs_of_neg h] at s
  exact same_frame (e.trans A.turn_frame) (Sq.turn_norm ha.1)
    (x.trans x'.symm) (y.trans y'.symm) (s.trans eu.symm) (c.trans du.symm)

end Domino.Free
