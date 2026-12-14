import Tn5.Width
noncomputable section
namespace Tn5
variable {A B C : Sq}

/-- Alternative choices of the first side of the same oriented square. -/
structure Frame (A B : Sq) : Prop where
  x : B.x = A.x
  y : B.y = A.y
  w : ∀ u v, B.w u v = A.w u v
  axis : ∀ u v, B.Axis u v ↔ A.Axis u v
  has : ∀ x y, B.Has x y ↔ A.Has x y
  inn : ∀ x y, B.Inn x y ↔ A.Inn x y

theorem Frame.refl (A : Sq) : Frame A A :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
theorem Frame.trans (h : Frame A B) (i : Frame B C) : Frame A C :=
  ⟨i.x.trans h.x,i.y.trans h.y,fun u v => (i.w u v).trans (h.w u v),
    fun u v => (i.axis u v).trans (h.axis u v),
    fun u v => (i.has u v).trans (h.has u v),fun u v => (i.inn u v).trans (h.inn u v)⟩

namespace Sq

def turn (A : Sq) : Sq := ⟨A.x,A.y,-A.s,A.c⟩
theorem turn_frame (A : Sq) : Frame A A.turn := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · intro u v
    simp only [w,turn]
    rw [show -A.s*u + A.c*v=A.c*v-A.s*u by ring,
        show -A.s*v-A.c*u=-(A.c*u+A.s*v) by ring,abs_neg,add_comm]
  · intro u v
    simp only [Axis,turn,neg_neg]
    tauto
  · intro u v
    simp only [Has,turn]
    rw [show -A.s*(u-A.x)+A.c*(v-A.y)=A.c*(v-A.y)-A.s*(u-A.x) by ring,
      show -A.s*(v-A.y)-A.c*(u-A.x)=-(A.c*(u-A.x)+A.s*(v-A.y)) by ring,abs_neg]
    exact and_comm
  · intro u v
    simp only [Inn,turn]
    rw [show -A.s*(u-A.x)+A.c*(v-A.y)=A.c*(v-A.y)-A.s*(u-A.x) by ring,
      show -A.s*(v-A.y)-A.c*(u-A.x)=-(A.c*(u-A.x)+A.s*(v-A.y)) by ring,abs_neg]
    exact and_comm

theorem turn_norm (h : A.c^2+A.s^2=1) : A.turn.c^2+A.turn.s^2=1 := by
  simp only [turn]
  linarith
theorem normalize (A : Sq) (h : A.c^2+A.s^2=1) : ∃ B, Frame A B ∧ B.Unit := by
  have h1 := turn_norm h
  have h2 := turn_norm h1
  have h3 := turn_norm h2
  have f := A.turn_frame
  have f2 := f.trans A.turn.turn_frame
  rcases le_total |A.s| |A.c| with hs|hs
  · rcases le_total 0 A.c with hc|hc
    · rw [abs_of_nonneg hc] at hs
      exact ⟨A,Frame.refl A,h,hs⟩
    · rw [abs_of_nonpos hc] at hs
      exact ⟨A.turn.turn,f2,h2,by simpa [turn] using hs⟩
  · rcases le_total A.s 0 with ht|ht
    · rw [abs_of_nonpos ht] at hs
      exact ⟨A.turn,f,h1,hs⟩
    · rw [abs_of_nonneg ht] at hs
      exact ⟨A.turn.turn.turn,f2.trans A.turn.turn.turn_frame,h3,by simpa [turn] using hs⟩
end Sq
end Tn5
