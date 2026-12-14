import DomParity
import DomGrid

noncomputable section
namespace Domino
open Set
variable {m : ℕ} {a W Z : ℝ}

/-- Both parity formulas hold on the entire closed interval, including the join. -/
theorem even_rule (hm : 1 ≤ m) (ha : 0 < a)
    (lo : 2*a ≤ Z) (hi : Z ≤ a*(4-Real.sqrt 2)) (W : ℝ) :
    Fits (2*m) a W Z ↔ a*m ≤ W := by
  have h : Z/a ≤ ceiling := (div_le_iff₀ ha).mpr (by unfold ceiling;linarith only [hi])
  have l := (le_div_iff₀ ha).mpr lo
  rw [normalize ha, mul_comm a, ← le_div_iff₀ ha]
  exact ⟨even_lower hm h,fun k => grid le_rfl k l⟩

theorem odd_rule (hm : 2 ≤ m) (ha : 0 < a)
    (lo : 2*a ≤ Z) (hi : Z ≤ a*(4-Real.sqrt 2)) (W : ℝ) :
    Fits (2*m+1) a W Z ↔ min (a*(m+1)) (a*(m+2+Real.sqrt 2)-Z) ≤ W := by
  rcases le_total Z (a*(1+Real.sqrt 2)) with h|h
  · rw [min_eq_left (by linarith only [h] : a*(m+1) ≤ a*(m+2+Real.sqrt 2)-Z),
      normalize ha,mul_comm a,←le_div_iff₀ ha]
    have z : Z/a ≤ 1+Real.sqrt 2 := (div_le_iff₀ ha).mpr (by linarith only [h])
    refine ⟨short_odd_lower z,fun k => grid (m:=m+1) (by omega) ?_ ((le_div_iff₀ ha).mpr lo)⟩
    simpa only [Nat.cast_add,Nat.cast_one] using k
  rw [min_eq_right (by linarith only [h] : a*(m+2+Real.sqrt 2)-Z ≤ a*(m+1)),
    sub_le_iff_le_add]
  exact rectangle hm ha h hi row_wide twin_bound W

/-- The 2:1 case with ten tiles needs no row-potential estimate. -/
theorem ten_unit (L : ℝ) : Fits 10 1 (2*L) L ↔ 5/2 ≤ L := by
  constructor
  · intro g
    by_contra! lt
    have z : L ≤ ceiling := by unfold ceiling;linarith [rtRange.2]
    have b := count_bound (by decide) z g
    norm_num at b
    linarith
  intro h
  exact grid (m:=5) (by decide) (by norm_num;linarith) (by linarith)

theorem ten (ha : 0 < a) (L : ℝ) : Fits 10 a (2*L) L ↔ a*(5/2) ≤ L := by
  rw [normalize ha,mul_div_assoc,ten_unit,le_div_iff₀ ha,mul_comm]

end Domino
