import GridApex

/-! A center beyond two sides of the mesh hits its corner. -/
noncomputable section
namespace EquiGrid
variable {A B C D : ℝ}

theorem vertex_one (u : Dir A B) (l : A^2+C^2=1) (r : B^2+D^2=1)
    {x y : ℝ} (a : x ≤ 0) (b : y ≤ 0)
    (f : half B D ≤ d+q*x) (g : half A C ≤ d+q*y) :
    A*(0-x)+B*(0-y) ≤ 1/2 := by
  have lx : -(1/2) ≤ x := by
    apply le_of_mul_le_mul_left _ qpos
    linarith [halflo r,edgeRange]
  have ly : -(1/2) ≤ y := by
    apply le_of_mul_le_mul_left _ qpos
    linarith [halflo l,edgeRange]
  rcases le_total 0 A with p|p
  · rcases le_total 0 B with t|t
    · apply le_of_mul_le_mul_left _ qpos
      linarith only [apex_budget u l r p t,mul_le_mul_of_nonneg_left f p,
        mul_le_mul_of_nonneg_left g t]
    · linarith only [mul_nonneg_of_nonpos_of_nonpos t b,
        mul_le_mul_of_nonneg_left lx p, comp l,le_abs_self A]
  · have q' := mul_nonneg_of_nonpos_of_nonpos p a
    linarith only [q',mul_le_mul_of_nonneg_right
      (le_trans (le_abs_self _) (comp r)) (show 0 ≤ 0-y by linarith),ly]

theorem vertex_axis (u : Dir A B) (l : A^2+C^2=1) (r : B^2+D^2=1)
    {x y : ℝ} (a : x ≤ 0) (b : y ≤ 0)
    (f : half B D ≤ d+q*x) (g : half A C ≤ d+q*y) :
    |A*(0-x)+B*(0-y)| ≤ 1/2 := by
  rw [abs_le]
  refine ⟨?_,vertex_one u l r a b f g⟩
  have v : Dir (-A) (-B) := by unfold Dir at *; linarith
  have t := vertex_one v (C:=C) (D:=D) (by linarith) (by linarith) a b
    (by simpa [half] using f) (by simpa [half] using g)
  linarith only [t]

theorem vertex (n : ℕ) (s : Frame A B C D)
    {x y : ℝ} (a : x ≤ 0) (b : y ≤ 0)
    (f : half B D ≤ d+q*x) (g : half A C ≤ d+q*y) :
    Marked n A B C D x y := by
  refine ⟨0,0,n,by omega,?_⟩
  unfold At
  simp only [Nat.cast_zero]
  refine ⟨vertex_axis s.u s.l s.r a b f g,vertex_axis s.v
    (C:=A) (D:=B) (by linarith [s.l]) (by linarith [s.r]) a b ?_ ?_⟩
  · simpa [half,add_comm] using f
  · simpa [half,add_comm] using g

end EquiGrid
