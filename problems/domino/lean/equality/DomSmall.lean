import DomComplete

/-! The two small odd cases. Three tiles can be tested by two interior points. -/
noncomputable section
namespace Domino
open Tn5
variable {a W Z : ℝ}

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

private theorem small_low {h z : ℝ} (hu : h ≤ k) (lo : h ≤ z)
    (hi : z ≤ Z/2) (hz : Z ≤ ceiling) : |0.99-z| < 1-h := by
  unfold ceiling at hz
  unfold k at hu
  rw [abs_lt]
  constructor <;> linarith only [lo,hi,hz,hu,rtRange.2]

private theorem marked {S : Sq} (u : S.Unit) (inside : S.h ≤ S.x ∧ S.x+S.h ≤ W ∧
    S.h ≤ S.y ∧ S.y+S.h ≤ Z) (hw : W < 2) (hz : Z ≤ ceiling) :
    S.Inn (W/2) 0.99 ∨ S.Inn (W/2) (Z-0.99) := by
  obtain ⟨a,b,c,d⟩ := inside
  have x : |W/2-S.x| < 1-S.h := by rw [abs_lt]; constructor <;> linarith
  rcases le_total S.y (Z/2) with l|l
  · exact Or.inl (inner_box u x (small_low u.h_hi c l hz))
  right
  apply inner_box u x
  rw [show Z-0.99-S.y = -(0.99-(Z-S.y)) by ring,abs_neg]
  exact small_low u.h_hi (by linarith) (by linarith) hz

theorem three_lower (hz : Z ≤ ceiling) (g : Fits 3 1 W Z) : 2 ≤ W := by
  by_contra! h
  obtain ⟨S,f⟩ := unit_model g
  have e (i : Fin 3) := marked (f.unit i) (f.inside i) h hz
  have exclude {i j : Fin 3} (ij : i ≠ j) {z : ℝ}
      (a : (S i).Inn (W/2) z) (b : (S j).Inn (W/2) z) : False :=
    (f.sep i j ij).out (f.unit i) (f.unit j) a.has b
  rcases e 0 with i|i <;> rcases e 1 with j|j <;> rcases e 2 with k|k <;>
    first | exact exclude (by decide) i j | exact exclude (by decide) i k |
            exact exclude (by decide) j k

theorem three_rule (ha : 0 < a) (lo : 2*a ≤ Z) (hi : Z ≤ a*(5*Real.sqrt 2/2-1))
    (W : ℝ) : Fits 3 a W Z ↔ 2*a ≤ W := by
  have hz : Z/a ≤ ceiling := (div_le_iff₀ ha).mpr (by unfold ceiling;linarith only [hi])
  rw [normalize ha,← le_div_iff₀ ha]
  exact ⟨three_lower hz,fun w => grid (m:=2) (by decide) (by simpa using w)
    ((le_div_iff₀ ha).mpr lo)⟩

theorem one_rule (ha : 0 < a) (lo : 2*a ≤ Z) (W : ℝ) : Fits 1 a W Z ↔ a ≤ W := by
  rw [normalize ha]
  constructor
  · intro g
    obtain ⟨S,f⟩ := unit_model g
    have b : 1 ≤ W/a := by linarith [(f.unit 0).h_lo,(f.inside 0).1,(f.inside 0).2.1]
    simpa only [one_mul] using (le_div_iff₀ ha).mp b
  intro h
  exact grid (m:=1) (by decide) (by simpa only [Nat.cast_one] using (one_le_div ha).mpr h)
    ((le_div_iff₀ ha).mpr lo)
end Domino
