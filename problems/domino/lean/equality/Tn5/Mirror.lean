import Tn5.Width
noncomputable section
namespace Tn5
variable {A B C P D : Sq} {L u v : ℝ}
namespace Sq

theorem mirror_w (A : Sq) (L u v : ℝ) : (A.mirror L).w u v = A.w (-u) v := by
  simp only [mirror,w]
  rw [show A.c*(-u)+A.s*v=-(A.c*u+ -A.s*v) by ring,
    show A.c*v-A.s*(-u)=A.c*v- -A.s*u by ring,abs_neg]
theorem Axis.mirror (h : A.Axis u v) (L : ℝ) : (A.mirror L).Axis (-u) v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Sq.mirror, Axis]
end Sq

theorem Along.mirror (h : Along A B u v) (L : ℝ) :
    Along (A.mirror L) (B.mirror L) (-u) v := by
  unfold Along at *
  rw [Sq.mirror_w,Sq.mirror_w,neg_neg]
  simp only [Sq.mirror]
  linarith
theorem Sep.mirror (h : Sep A B) (L : ℝ) : Sep (A.mirror L) (B.mirror L) := by
  obtain ⟨x,y,ho,hs⟩ := h
  exact ⟨-x,y,ho.imp (fun h => h.mirror L) (fun h => h.mirror L),hs.mirror L⟩

end Tn5
