import GridEdge
import GridVertex
import GridMesh

/-! One covering theorem for all nonnegative integer mesh lengths. -/
noncomputable section
namespace EquiGrid

structure Domain (n : ℕ) (A B C D x y z : ℝ) : Prop where
  unit : Frame A B C D
  sum : x+y+z=n
  left : half B D ≤ d+q*x
  base : half A C ≤ d+q*y
  right : half (B-A) (D-C) ≤ d+q*z

variable {n : ℕ} {A B C D x y z : ℝ}

theorem Domain.turn (h : Domain n A B C D x y z) :
    Domain n (B-A) (-A) (D-C) (-C) y z x := by
  refine ⟨h.unit.turn,by linarith only [h.sum],?_,h.right,?_⟩
  · simpa [half] using h.base
  · rw [show -A-(B-A)= -B by ring,show -C-(D-C)= -D by ring]
    simpa [half] using h.left

theorem strip (h : Domain n A B C D x y z) (b : y ≤ 0) : Marked n A B C D x y := by
  rcases le_total x 0 with a|a
  · exact vertex n h.unit a b h.left h.base
  rcases le_total z 0 with c|c
  · exact unturn h.sum (vertex n h.turn.unit b c h.turn.left h.turn.base)
  exact edge h.unit h.sum a c b h.base

theorem cover (h : Domain n A B C D x y z) : Marked n A B C D x y := by
  rcases le_total y 0 with b|b
  · exact strip h b
  rcases le_total z 0 with c|c
  · exact unturn h.sum (strip h.turn c)
  rcases le_total x 0 with a|a
  · exact unturn h.sum (unturn h.turn.sum (strip h.turn.turn a))
  exact mesh h.unit a b (by linarith only [h.sum,c])

end EquiGrid
