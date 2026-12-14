import Tn5.Basic
noncomputable section
namespace Tn5
variable {A B : Sq} {u v : ℝ}

theorem ltwo {a b : ℝ} (hs : a^2+b^2=1) :
    1/2 ≤ (|a|+|b|)/2 ∧ (|a|+|b|)/2 ≤ k := by
  have h : |a|^2+|b|^2=1 := by simpa only [sq_abs] using hs
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  constructor
  · nlinarith [mul_nonneg ha hb]
  · nlinarith [k_pos, k_sq, sq_nonneg (|a|-|b|)]

namespace Sq
theorem Unit.c_nonneg (hu : A.Unit) : 0 ≤ A.c := (abs_nonneg _).trans hu.2
theorem Unit.c_pos (hu : A.Unit) : 0 < A.c := by
  have h := abs_le.mp hu.2
  nlinarith [hu.1,hu.c_nonneg]
theorem Unit.c_le (hu : A.Unit) : A.c ≤ 1 := by nlinarith [hu.1,sq_nonneg A.s]
theorem Unit.abs_s_le (hu : A.Unit) : |A.s| ≤ k := by
  have hs : A.c^2+|A.s|^2=1 := by rw [sq_abs]; exact hu.1
  nlinarith [hu.2,abs_nonneg A.s, k_pos,k_sq]
theorem Unit.k_le_c (hu : A.Unit) : k ≤ A.c := by
  have hs : A.c^2+|A.s|^2=1 := by rw [sq_abs]; exact hu.1
  nlinarith [hu.2,abs_nonneg A.s,hu.c_nonneg,k_sq]
theorem Unit.h_lo (hu : A.Unit) : 1/2 ≤ A.h := by
  simpa only [h,abs_of_nonneg hu.c_nonneg] using (ltwo hu.1).1
theorem Unit.h_hi (hu : A.Unit) : A.h ≤ k := by
  simpa only [h,abs_of_nonneg hu.c_nonneg] using (ltwo hu.1).2
theorem Unit.frame (hu : A.Unit) (u v : ℝ) :
    (A.c*u+A.s*v)^2+(A.c*v-A.s*u)^2=u^2+v^2 := by
  linear_combination (u^2+v^2)*hu.1
theorem Unit.w_lo (hu : A.Unit) (hn : u^2+v^2=1) : 1/2 ≤ A.w u v :=
  (ltwo ((hu.frame u v).trans hn)).1
theorem Unit.w_hi (hu : A.Unit) (hn : u^2+v^2=1) : A.w u v ≤ k :=
  (ltwo ((hu.frame u v).trans hn)).2
theorem Unit.w1 (hu : A.Unit) : A.w 1 0 = A.h := by
  simp [w,h,abs_of_nonneg hu.c_nonneg]
theorem Unit.w2 (hu : A.Unit) : A.w 0 1 = A.h := by
  simp [w,h,abs_of_nonneg hu.c_nonneg,add_comm]
theorem w_neg (A : Sq) (u v : ℝ) : A.w (-u) (-v) = A.w u v := by
  unfold w
  rw [show A.c*(-u)+A.s*(-v)=-(A.c*u+A.s*v) by ring,
      show A.c*(-v)-A.s*(-u)=-(A.c*v-A.s*u) by ring,abs_neg,abs_neg]
theorem w_mul (A : Sq) (u v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    A.w (a*u) (a*v) = a*A.w u v := by
  unfold w
  rw [show A.c*(a*u)+A.s*(a*v) = a*(A.c*u+A.s*v) by ring,
      show A.c*(a*v)-A.s*(a*u) = a*(A.c*v-A.s*u) by ring, abs_mul,abs_mul,abs_of_nonneg ha]
  ring
theorem w_nonneg (A : Sq) (u v : ℝ) : 0 ≤ A.w u v := by unfold w; positivity
theorem Axis.norm (ha : A.Axis u v) (hu : A.Unit) : u^2+v^2=1 := by
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> nlinarith [hu.1]
theorem Axis.neg (ha : A.Axis u v) : A.Axis (-u) (-v) := by
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Axis]
end Sq

theorem Along.rev (hs : Along A B u v) : Along B A (-u) (-v) := by
  unfold Along at *
  rw [Sq.w_neg,Sq.w_neg]
  linarith
theorem Sep.symm (hs : Sep A B) : Sep B A := by
  obtain ⟨x,y,h,hxy⟩ := hs
  exact ⟨-x,-y,h.elim (fun h => .inr h.neg) (fun h => .inl h.neg),hxy.rev⟩
theorem Along.one (hs : Along A B u v) (ha : A.Unit) (hb : B.Unit)
    (hn : u^2+v^2=1) : 1 ≤ u*(B.x-A.x)+v*(B.y-A.y) := by
  unfold Along at hs
  linarith [ha.w_lo hn,hb.w_lo hn]
theorem Sep.dist_sq (hs : Sep A B) (ha : A.Unit) (hb : B.Unit) :
    1 ≤ (B.x-A.x)^2 + (B.y-A.y)^2 := by
  obtain ⟨u,v,h,hsep⟩ := hs
  have hn := h.elim (fun hg => hg.norm ha) (fun hg => hg.norm hb)
  have hd := hsep.one ha hb hn
  have h1 : (u*(B.x-A.x)+v*(B.y-A.y))^2+(u*(B.y-A.y)-v*(B.x-A.x))^2 =
      (B.x-A.x)^2+(B.y-A.y)^2 := by
    linear_combination ((B.x-A.x)^2+(B.y-A.y)^2)*hn
  rw [← h1]
  nlinarith [sq_nonneg (u*(B.y-A.y)-v*(B.x-A.x))]
end Tn5
