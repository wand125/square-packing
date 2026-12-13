import ExactScale
import ExactEntries

/-! The exact 56-square result in the same geometric model as the grid bound. -/
noncomputable section
namespace EquiGrid

theorem unit_witness : ∃ S : Fin 56 → Square, Packing 1 (11+2/Real.sqrt 3) S := by
  have p := Witness.Tile.arrangement Witness.ready0
  have h : Witness.L0.length = 56 := by decide +kernel
  rwa [h] at p

theorem packing_iff {a L : ℝ} (ha : 0 < a) :
    (∃ S : Fin 56 → Square, Packing a L S) ↔ a*(11+2/Real.sqrt 3) ≤ L := by
  constructor
  · rintro ⟨P,w⟩
    exact fifty_six ha P w
  · intro w
    obtain ⟨T,t⟩ := unit_witness
    exact ⟨_,scaled ha t w⟩

theorem minimum {a : ℝ} (ha : 0 < a) :
    IsLeast {L : ℝ | ∃ S : Fin 56 → Square, Packing a L S} (a*(11+2/Real.sqrt 3)) :=
  ⟨(packing_iff ha).mpr le_rfl,fun _ h => (packing_iff ha).mp h⟩

end EquiGrid
