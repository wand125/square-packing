import DomMark
import DomComplete

/-! The two small odd cases. Three tiles can be tested by two interior points. -/
noncomputable section
namespace Domino
open Tn5
variable {a W Z : ℝ}

theorem three_rule (ha : 0 < a) (lo : 2*a ≤ Z) (hi : Z ≤ a*(4-Real.sqrt 2))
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
