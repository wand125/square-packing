import MeshExact

/-! The other orientation of a narrow domino yields a stronger count for
sixteen squares. -/
noncomputable section
namespace Stagger
variable {a W H : ℝ}

def Square.transpose (P : Square) : Square := ⟨P.y,P.x,P.s,P.c,by linarith only [P.unit]⟩

theorem transpose_box (P : Square) (a : ℝ) :
    P.transpose.box a = Prod.swap ⁻¹' P.box a := by
  ext r
  simp only [Square.box,Square.transpose,Set.mem_preimage,Set.mem_setOf_eq,Prod.fst_swap,Prod.snd_swap]
  rw [add_comm (P.s*(r.1-P.y)),
    show -P.c*(r.1-P.y)+P.s*(r.2-P.x) = -(-P.s*(r.2-P.x)+P.c*(r.1-P.y)) by ring,abs_neg]

theorem transpose_interior {P : Square} {r : ℝ × ℝ}
    (h : r ∈ interior (P.transpose.box a)) : r.swap ∈ interior (P.box a) := by
  have sub : Prod.swap ⁻¹' (interior (P.transpose.box a)) ⊆ P.box a := by
    intro u f
    have ht : u.swap ∈ P.transpose.box a := interior_subset f
    rwa [transpose_box,Set.mem_preimage,Prod.swap_swap] at ht
  exact interior_maximal sub (isOpen_interior.preimage continuous_swap) h

theorem Packing.transpose {ι : Type} {S : ι → Square} (t : Packing a W H S) :
    Packing a H W (fun i => (S i).transpose) := by
  constructor
  · intro i r u
    rw [transpose_box] at u
    have ht : r.swap ∈ Rectangle W H := t.1 i u
    exact ⟨ht.2,ht.1⟩
  · intro i j ne
    refine Set.disjoint_left.mpr ?_
    intro r u v
    exact Set.disjoint_left.mp (t.2 i j ne) (transpose_interior u) (transpose_interior v)

/-- Two and three marks on alternating rows, for six rows. -/
theorem dn16 (ha : 0 < a) : IsLeast (DominoSides a 16) (3*a) := by
  constructor
  · apply grid_upper (m:=6) (k:=3) ha _ _ (by decide)
    · push_cast; linarith only
    · push_cast; linarith only
  · rintro L ⟨S,pack⟩
    by_contra! small
    have w : L < a*(3:ℕ) := by push_cast; linarith only [small]
    have h : 2*L ≤ a*(2*d+(5:ℕ)*q) := by
      have g := height_lower 5
      push_cast at g ⊢
      linarith only [small,ha,mul_le_mul_of_nonneg_left g ha.le]
    have le := grid_bound (m:=3) (k:=5) (by decide) ha w h _ pack.transpose
    rw [Fintype.card_fin] at le
    exact (by decide : ¬ 16 ≤ capacity 3 5) le

end Stagger
