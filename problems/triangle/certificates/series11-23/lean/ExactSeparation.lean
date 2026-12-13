import ExactSupport

/-! A weak inequality of support values separates the two interiors,
including the case of contact at the common support line. -/
noncomputable section
namespace EquiGrid.Witness
open scoped Topology
open Filter

theorem perturb {z : ℝ × ℝ} {S : Set (ℝ × ℝ)} (h : z ∈ interior S)
    {a b : ℝ} (v : a ≠ 0 ∨ b ≠ 0) :
    ∃ p ∈ S, a*z.1+b*z.2 < a*p.1+b*p.2 := by
  let g : ℝ → ℝ × ℝ := fun t => (z.1+t*a,z.2+t*b)
  have c : Continuous g := by unfold g; fun_prop
  have e : g 0 = z := by simp [g]
  have near : ∀ᶠ w in 𝓝 (g 0), w ∈ S := by
    rw [e,eventually_mem_set]
    exact mem_interior_iff_mem_nhds.mp h
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have adj : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ∈ S :=
    (tendsto_nhdsWithin_of_tendsto_nhds (c.tendsto 0)).eventually near
  obtain ⟨t,p,k⟩ := (pos.and adj).exists
  have r : 0 < a^2+b^2 := by
    rcases v with i|i
    · linarith only [sq_pos_of_ne_zero i,sq_nonneg b]
    · linarith only [sq_pos_of_ne_zero i,sq_nonneg a]
  refine ⟨g t,k,?_⟩
  dsimp [g]
  linarith only [mul_pos p r]

namespace Tile
variable {P Q : Tile}

def Apart (P Q : Tile) : Prop :=
  Disjoint (interior (P.square.box 1)) (interior (Q.square.box 1))

theorem disjoint (v : P.valid=true) (w : Q.valid=true) {a b : Int}
    (sep : P.test Q a b = true) : Apart P Q := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Root.nn_iff,Root.vn,Root.va,Root.vs] at sep
  apply Set.disjoint_left.mpr
  intro z p g
  have n : (a:ℝ) ≠ 0 ∨ (b:ℝ) ≠ 0 := by exact_mod_cast sep.1
  obtain ⟨y,t,f⟩ := perturb p n
  have h := upper v (Root.ofInt a) (Root.ofInt b) t
  have i := upper w (Root.ofInt (-a)) (Root.ofInt (-b)) (interior_subset g)
  simp only [Root.vi,Int.cast_neg] at h i
  have j := mul_pos (positive v) (positive w)
  linarith only [mul_le_mul_of_nonneg_left h (positive w).le,
    mul_le_mul_of_nonneg_left i (positive v).le,sep.2,mul_lt_mul_of_pos_left f j]

theorem row_apart {L : List Tile} {k : ℕ} (pv : P.valid=true)
    (checked : P.row L k = true) (good : ∀ R ∈ L, R.valid = true) :
    ∀ R ∈ L, Apart P R := by
  induction L generalizing k with
  | nil => simp
  | cons Q L ih =>
    simp only [row,Bool.and_eq_true] at checked
    intro R h
    rcases List.mem_cons.mp h with rfl|r
    · exact disjoint pv (good _ (by simp)) checked.1
    · exact ih checked.2 (fun T a => good T (List.mem_cons.mpr (.inr a))) R r

def Ready (L : List Tile) : Prop :=
  (∀ R ∈ L, R.valid = true) ∧ L.Pairwise Apart

theorem ready_nil : Ready [] := by simp [Ready]

theorem prepend {L : List Tile} {k : ℕ} (p : P.valid=true)
    (s : P.row L k = true) (t : Ready L) : Ready (P::L) := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨row_apart p s t.1,t.2⟩⟩
  intro Q h
  rcases List.mem_cons.mp h with rfl|r
  · exact p
  · exact t.1 Q r

theorem arrangement {L : List Tile} (t : Ready L) :
    ∃ S : Fin L.length → Square, Packing 1 (11+2/Real.sqrt 3) S := by
  refine ⟨fun i => L[i.val].square,?_,?_⟩
  · intro i
    exact contained (t.1 _ (List.getElem_mem i.isLt))
  · intro i j h
    have g := List.pairwise_iff_getElem.mp t.2
    have ne : i.val ≠ j.val := fun v => h (Fin.ext v)
    rcases lt_or_gt_of_ne ne with u|u
    · exact g _ _ i.isLt j.isLt u
    · exact Disjoint.symm (g _ _ j.isLt i.isLt u)

end Tile
end EquiGrid.Witness
