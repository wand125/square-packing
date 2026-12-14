import DomModel

/-! The two small odd cases. Three tiles can be tested by two interior points. -/
noncomputable section
namespace Domino
open Tn5
variable {W Z : ℝ}

/-- A concentric open axis-parallel square common to all orientations. -/
theorem inner_box {S : Sq} (u : S.Unit) {x y : ℝ}
    (x0 : |x-S.x| < 1-S.h) (y0 : |y-S.y| < 1-S.h) : S.Inn x y := by
  have q (b c : ℝ) (hb : |b| < 1-S.h) (hc : |c| < 1-S.h) :
      |S.c*b + S.s*c| < 1/2 := by
    calc
      _ ≤ |S.c*b| + |S.s*c| := abs_add_le _ _
      _ = S.c*|b|+|S.s| * |c| := by rw [abs_mul,abs_mul,abs_of_pos u.c_pos]
      _ < S.c*(1-S.h)+|S.s| * (1-S.h) := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hb u.c_pos) (mul_le_mul_of_nonneg_left hc.le (abs_nonneg _))
      _ = 2*S.h*(1-S.h) := by unfold Sq.h;ring
      _ ≤ 1/2 := by nlinarith [sq_nonneg (2*S.h-1)]
  constructor
  · exact q _ _ x0 y0
  rw [sub_eq_add_neg,← mul_neg]
  exact q _ _ y0 (by rwa [abs_neg])

/-- At the height endpoint the vertical slack of the common inner box
    can vanish. A horizontal gain of 5ε absorbs a vertical loss of ε. -/
private theorem inner_gain {S : Sq} (u : S.Unit) {x y ε : ℝ}
    (he : 0 < ε) (hs : 1/4 ≤ |S.s|)
    (hx : |x-S.x| ≤ 1-S.h-5*ε) (hy : |y-S.y| ≤ 1-S.h+ε) : S.Inn x y := by
  have cap : S.c*(1-S.h)+|S.s| * (1-S.h) ≤ 1/2 := by
    rw [← add_mul,show S.c+|S.s|=2*S.h by unfold Sq.h; ring]
    nlinarith only [sq_nonneg (2*S.h-1)]
  constructor
  · calc
      _ ≤ |S.c*(x-S.x)| + |S.s*(y-S.y)| := abs_add_le _ _
      _ = S.c*|x-S.x|+|S.s| * |y-S.y| := by rw [abs_mul,abs_mul,abs_of_pos u.c_pos]
      _ < 1/2 := by
        have a := mul_le_mul_of_nonneg_left hx u.c_nonneg
        have b := mul_le_mul_of_nonneg_left hy (abs_nonneg S.s)
        have c := mul_pos he (show 0 < 5*S.c-|S.s| by linarith [u.2])
        linarith only [a,b,c,cap]
  calc
    _ ≤ |S.c*(y-S.y)| + |S.s*(x-S.x)| := abs_sub _ _
    _ = S.c*|y-S.y|+|S.s| * |x-S.x| := by rw [abs_mul,abs_mul,abs_of_pos u.c_pos]
    _ < 1/2 := by
      have a := mul_le_mul_of_nonneg_left hx (abs_nonneg S.s)
      have b := mul_le_mul_of_nonneg_left hy u.c_nonneg
      have c := mul_pos he (show 0 < 5*|S.s|-S.c by linarith [u.c_le])
      linarith only [a,b,c,cap]

private theorem mark_one {S : Sq} (u : S.Unit) {x y z ε : ℝ}
    (he : 0 < ε) (se : ε ≤ 1/100) (hx : |x-S.x| ≤ 1-S.h-5*ε)
    (lo : S.h ≤ z) (hi : z ≤ Z/2) (hz : Z ≤ 4-Real.sqrt 2)
    (eq : |y-S.y| = |1-ε-z|) : S.Inn x y := by
  rcases lt_or_ge |S.s| (1/4) with hs|hs
  · apply inner_box u (by linarith only [he,hx])
    rw [eq,abs_lt]
    have small : S.h ≤ 5/8 := by unfold Sq.h; linarith [u.c_le]
    constructor <;> linarith only [small,hi,hz,rtRange.1,lo,se,he]
  apply inner_gain u he hs hx
  rw [eq,abs_le]
  have hh := u.h_hi
  unfold k at hh
  constructor <;> linarith only [hh,hi,hz,lo,he]

private def slack (W : ℝ) := min (1/100) ((1-W/2)/5)

private theorem marked {S : Sq} (u : S.Unit) (inside : S.h ≤ S.x ∧ S.x+S.h ≤ W ∧
    S.h ≤ S.y ∧ S.y+S.h ≤ Z) (hw : W < 2) (hz : Z ≤ 4-Real.sqrt 2) :
    S.Inn (W/2) (1-slack W) ∨ S.Inn (W/2) (Z-(1-slack W)) := by
  obtain ⟨a,b,c,d⟩ := inside
  have he : 0 < slack W := lt_min (by norm_num) (by linarith)
  have se : slack W ≤ 1/100 := min_le_left _ _
  have we : slack W ≤ (1-W/2)/5 := min_le_right _ _
  have x : |W/2-S.x| ≤ 1-S.h-5*slack W := by rw [abs_le]; constructor <;> linarith
  rcases le_total S.y (Z/2) with l|l
  · exact Or.inl (mark_one u he se x c l hz rfl)
  right
  apply mark_one (z := Z-S.y) u he se x (by linarith) (by linarith) hz
  rw [show Z-(1-slack W)-S.y = -(1-slack W-(Z-S.y)) by ring,abs_neg]

theorem three_lower (hz : Z ≤ 4-Real.sqrt 2) (g : Fits 3 1 W Z) : 2 ≤ W := by
  by_contra! h
  obtain ⟨S,f⟩ := unit_model g
  have e (i : Fin 3) := marked (f.unit i) (f.inside i) h hz
  have exclude {i j : Fin 3} (ij : i ≠ j) {z : ℝ}
      (a : (S i).Inn (W/2) z) (b : (S j).Inn (W/2) z) : False :=
    (f.sep i j ij).out (f.unit i) (f.unit j) a.has b
  rcases e 0 with i|i <;> rcases e 1 with j|j <;> rcases e 2 with k|k <;>
    first | exact exclude (by decide) i j | exact exclude (by decide) i k |
            exact exclude (by decide) j k

end Domino
