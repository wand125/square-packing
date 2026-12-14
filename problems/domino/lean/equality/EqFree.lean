import EqFreePair

/-! All offsets allowed by the column inequalities are feasible.
    These are explicit tilted and upright closed unit squares; boundary
    contact is allowed. The wider height range here is for sufficiency only. -/
noncomputable section
namespace Domino.Free
open Domino.Build Independent101
variable {m k : ℕ} {Z : ℝ} {a b : Fin m → ℝ}

theorem placed (h : Allowed Z k a b) (lo : 2 ≤ Z) (hi : Z ≤ 2+Real.sqrt 2) :
    Placed 1 (m+gap Z) Z (tiles Z k a b) := by
  constructor
  · rintro (i|_)
    · exact brick_box h hi i
    exact diamond_box h lo hi
  rintro (i|_) (j|_) ne
  · exact brick_pair h hi (fun e => ne (congrArg Sum.inl e))
  · exact brick_diamond h hi i
  · exact (brick_diamond h hi j).symm
  exact (ne (congrArg Sum.inr (Subsingleton.elim _ _))).elim

theorem brick_center (Z : ℝ) (k : ℕ) (a b : Fin m → ℝ) (i : Wall m) :
    let t := tiles Z k a b (Sum.inl i)
    (center t).x = column Z k i.1+1/2 ∧
    (center t).y = bottom Z a b i+1/2 ∧ t.angle = 0 := by
  simp [tiles,brick,center]

theorem diamond_center (Z : ℝ) (k : ℕ) (a b : Fin m → ℝ) :
    let t := tiles Z k a b (Sum.inr ())
    (center t).x = (k:ℝ)+gap Z/2 ∧ (center t).y = Z/2 ∧ t.angle = Real.pi/4 := by
  simp [tiles,diamond,center,centerX,Real.cos_pi_div_four,Real.sin_pi_div_four]

/-- A fixed relabelling from the pair of rows and the distinguished square. -/
def labels (m : ℕ) : Fin (2*m+1) ≃ Sum (Wall m) Unit :=
  (Fintype.equivFinOfCardEq (by simp [Wall,Nat.mul_comm])).symm

theorem placed_fin (h : Allowed Z k a b) (lo : 2 ≤ Z) (hi : Z ≤ 2+Real.sqrt 2) :
    Placed 1 (m+gap Z) Z (tiles Z k a b ∘ labels m) := by
  have hf := placed h lo hi
  exact ⟨fun i => hf.1 (labels m i),
    fun i j ne => hf.2 _ _ ((labels m).injective.ne ne)⟩

def nineTiles (k : ℕ) (a b : Fin 4 → ℝ) : Fin 9 → Tile :=
  tiles H k a b ∘ labels 4

/-- Cases k=1,2,3 and every real pair of offsets in each free column.
    Column i has index 0,1,2,3 from left to right. -/
theorem nine_placed (k : ℕ) (a b : Fin 4 → ℝ)
    (hk : k=1 ∨ k=2 ∨ k=3)
    (low : ∀ i, 0 ≤ a i) (high : ∀ i, 0 ≤ b i)
    (pair : ∀ i, a i+b i ≤ Real.sqrt 2/3)
    (near : ∀ i : Fin 4, i.val+1=k ∨ i.val=k → a i=0 ∧ b i=0) :
    Placed 1 (2*H) H (nineTiles k a b) := by
  have h : Allowed H k a b :=
    ⟨by omega,by omega,low,high,fun i => by unfold H; linarith only [pair i],near⟩
  have lo : 2 ≤ H := by unfold H; linarith [rtRange.1]
  have hi : H ≤ 2+Real.sqrt 2 := by unfold H; linarith [rtRange.1]
  have hw : (4:ℕ)+gap H = 2*H := by norm_num [gap,H]; ring
  rw [← hw]
  exact placed_fin h lo hi

#print axioms placed
#print axioms nine_placed

end Domino.Free
