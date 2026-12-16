import TriGeo
import GeoTurns

namespace S11.Tri
open Trial
namespace Local
variable {A : Oct} {a : Tile} {n k : Nat}

/-- The half-turn of the same square about a fixed point is a second
    square at the same angle. Its centre difference is twice the offset. -/
private theorem against_of {l h : Nat} {m : Box} (z : A.holds a)
    (e : Arc.options n k l h 1 true (2*(a.x-m.l)) (2*(a.y-m.b))) :
    (against A m n k).holds a := by
  have round : ((height n k 0 0 1 true / 2 : Nat):ℝ)*2 ≤ height n k l h 1 true := by
    change ((height n k 0 0 1 true / 2 : Nat):ℝ)*2 ≤ height n k 0 0 1 true
    exact_mod_cast Nat.div_mul_le_self (height n k 0 0 1 true) 2
  dsimp only [against]
  unfold Arc.options Arc.edge at e
  -- Collect the four cases into exactly the two unions used by the box code.
  apply unite_of
  refine (or_assoc.mpr e).imp ?_ ?_ <;> intro sides <;>
    apply unite_of <;> refine sides.imp ?_ ?_
  all_goals
    intro w
    apply clip_of z
    simp only [Int.cast_neg,Int.cast_natCast,Int.cast_mul,Int.cast_add,
      show Init.nx n k = Arc.X n k from rfl,show Init.ny n k = Arc.Y n k from rfl]
    linarith only [round,w]

private theorem screenList_of (hn : 0<n) (hk : k<n)
    (b : a.band n k (k+1)) (xs : List Nat) (mask : Nat) (z : A.holds a)
    (f : ∀ j ∈ xs, outside (dotBox j) a) :
    (screenList n k xs mask A).holds a := by
  induction xs generalizing mask A with
  | nil => exact z
  | cons j js ih =>
    rw [screenList]
    split
    · exact z
    refine ih (mask:=mask >>> 1) (A:=_) ?_ (fun j hj => f j (List.mem_cons_of_mem _ hj))
    split
    · have o := Arc.selected (over:=true) hn (Nat.lt_succ_self k) hk (Nat.lt_succ_self k) hk
        (by simp) b b (f j (by simp))
      rw [show k.succ-k=1 by omega] at o
      exact unite_of (o.imp (against_of z) (against_of z))
    exact z

end Local

theorem screen_sound : GuardSound Fits screen := by
  intro i t n k mask a A _ _ hn _ hk f b z
  rw [screen]
  split
  · exact z
  exact Local.screenList_of hn hk b _ _ z f.avoid

theorem post_sound (mask : Nat → Nat → Nat → Nat → Nat) :
    TrimSound Fits (postBox mask) := by
  intro i t n k a A hi ht hn en h b f u z
  have c := trim_sound hi ht hn en h b f u z
  exact screen_sound (mask:=mask i t n k) hi ht hn en h f u c

end S11.Tri
