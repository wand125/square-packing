import TriPlane
import TriGuardNat
import TriGoal

namespace S11.Tri
open Trial
open Local

/-- A half-turn about a point outside the interior gives a separating axis. -/
def Local.outside (m : Box) (a : Tile) :=
  Arc.axes a.p a.p (2*(a.x-m.l)) (2*(a.y-m.b))

def Own (m : Box) (a : Tile) := Init.Assigned m a ∧ Init.Nearby m a

/-- Only the assigned mark is tested. Each mask entry excludes an interior point. -/
structure Fits (i t : Nat) (a : Tile) : Prop where
  x0 : 0 ≤ a.x
  x1 : a.x ≤ Init.cap
  y0 : 0 ≤ a.y
  y1 : a.y ≤ Init.cap
  fence : Init.Fence a
  left : i=7 ∧ t=0 → a.y ≤ Init.half
  own : Own (dotBox (pointID i t)) a
  avoid : ∀ j ∈ forbidden i t, outside (dotBox j) a

variable {a : Tile} {A : Oct} {m : Box} {i t j n k : Nat}

private theorem around_of (x : 0 ≤ a.x) (y : 0 ≤ a.y) (v : Init.Nearby m a) :
    (around m).holds a := by
  obtain ⟨p,q,r,s⟩ := v
  simp only [around,Box.holds,Nat.cast_add,Nat.cast_ofNat]
  exact ⟨Init.infer_sub (by simpa using p) x,q,Init.infer_sub (by simpa using r) y,s⟩

theorem start_sound : StartSound Fits startBox := by
  intro i t n k a _ _ hn _ h f b
  apply Init.norm_of
  refine Init.meet_of (Init.meet_of ?_ ?_) ?_
  · have w := Init.wall_two hn h b
    rcases f.fence with ⟨p,q,r,s⟩
    exact ⟨w.trans p,Init.infer_sum ((add_le_add_right w _).trans q) f.x0,
      w.trans r,Init.infer_sum ((add_le_add_right w _).trans s) f.y0⟩
  · exact around_of f.x0 f.y0 f.own.2
  simp only [Init.leftSplit,Box.holds,Nat.cast_zero]
  refine ⟨f.x0,f.x1,f.y0,?_⟩
  split
  · next e => exact f.left e
  exact f.y1

theorem cutAt_of (hn : 0<n) (h : k≤n) (z : A.holds a)
    (e : Init.cut m a j (Arc.arg n k) ≤ 500000) : (cutAt A m j n k).holds a := by
  have r := mul_le_mul_of_nonneg_left e (Arc.pos hn k).le
  rcases j with _|(_|(_|j)) <;> simp only [Init.cut,Arc.dual hn h] at r <;>
    dsimp only [cutAt,score] <;> apply Local.clip_of z <;>
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_ofNat,
      Init.nd,Init.nx,Init.ny,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;>
    simp only [Arc.X,Arc.Y,Arc.D,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at r <;>
    linarith only [r]

theorem sweep_of (j : Nat) (hn : 0<n) (h : k<n) (b : a.band n k (k+1))
    (f : Fits i t a) (z : A.holds a) : (sweep i t n k j A).holds a := by
  rw [sweep,if_pos (A.valid_iff.mpr (Oct.holds_valid z))]
  exact unite_of ((Init.cut_endpoint hn b f.own.1 j).imp (cutAt_of hn h.le z) (cutAt_of hn h z))

theorem trim_sound : TrimSound Fits trimBox := by
  intro i t n k a A _ _ hn _ h _ f b z
  have s (j : Nat) {B : Oct} (w : B.holds a) := sweep_of j hn h b f w
  exact s 3 (s 2 (s 1 (s 0 z)))

end S11.Tri
