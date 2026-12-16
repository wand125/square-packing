import Tn5Width

noncomputable section
namespace Tn5
open Filter Topology
variable {A B C : Sq} {u v x y : ℝ}


/-- A single support bound for closed tiles and their concentric subsquares. -/
private theorem project (ha : A.Unit) (u v : ℝ) {r : ℝ}
    (l : |A.c*(x-A.x)+A.s*(y-A.y)| ≤ r) (k : |A.c*(y-A.y)-A.s*(x-A.x)| ≤ r) :
    u*(x-A.x)+v*(y-A.y) ≤ 2*r*A.w u v := by
  have term (p : ℝ) {z : ℝ} (h : |z| ≤ r) : p*z ≤ |p| *r := by
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  unfold Sq.w
  linarith only [term (A.c*u+A.s*v) l,term (A.c*v-A.s*u) k,
    congrArg (fun t : ℝ => t*(u*(x-A.x)+v*(y-A.y))) ha.1]

theorem Sq.Has.bound (h : A.Has x y) (ha : A.Unit) (u v : ℝ) :
    u*(x-A.x)+v*(y-A.y) ≤ A.w u v := by
  linarith only [project ha u v h.1 h.2]

theorem Sq.Inn.has (h : A.Inn x y) : A.Has x y := ⟨h.1.le,h.2.le⟩

theorem Along.out (hs : Along A B u v) (ha : A.Unit) (hb : B.Unit)
    (hn : 0<u^2+v^2) (hp : A.Has x y) (ht : B.Inn x y) : False := by
  have pos : 0 < B.w u v := by
    unfold Sq.w
    by_contra! z
    have c := abs_nonneg (B.c*u+B.s*v)
    have s := abs_nonneg (B.c*v-B.s*u)
    have p := hb.frame u v
    rw [abs_eq_zero.mp (le_antisymm (by linarith only [z,s]) c),
      abs_eq_zero.mp (le_antisymm (by linarith only [z,c]) s)] at p
    linarith only [p,hn]
  obtain ⟨r,b,l⟩ := exists_between (max_lt_iff.mpr ⟨ht.1,ht.2⟩)
  have p := project hb (-u) (-v) (max_lt_iff.mp b).1.le (max_lt_iff.mp b).2.le
  rw [Sq.w_neg] at p
  unfold Along at hs
  linarith only [hs,p,hp.bound ha u v,mul_lt_mul_of_pos_right l pos]

theorem Sep.out (hs : Sep A B) (ha : A.Unit) (hb : B.Unit)
    (hp : A.Has x y) (ht : B.Inn x y) : False := by
  obtain ⟨u,v,hax,hs⟩ := hs
  have hn := hax.elim (fun h => h.norm ha) (fun h => h.norm hb)
  exact hs.out ha hb (by linarith only [hn]) hp ht

/-- Alternative choices of the first side of the same oriented square. -/
structure Frame (A B : Sq) : Prop where
  has : ∀ x y, B.Has x y ↔ A.Has x y

theorem Frame.refl (A : Sq) : Frame A A :=
  ⟨fun _ _ => Iff.rfl⟩
theorem Frame.trans (h : Frame A B) (i : Frame B C) : Frame A C :=
  ⟨fun u v => (i.has u v).trans (h.has u v)⟩

namespace Sq

def turn (A : Sq) : Sq := ⟨A.x,A.y,-A.s,A.c⟩
theorem turn_frame (A : Sq) : Frame A A.turn := by
  refine ⟨?_⟩
  · intro u v
    simp only [Has,turn]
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
