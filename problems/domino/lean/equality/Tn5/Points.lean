import Tn5.Width
noncomputable section
namespace Tn5
open Filter Topology
variable {A B : Sq} {u v x y : ℝ}

private theorem component (u a : ℝ) (h : |a| ≤ 1/2) : u*a ≤ |u|/2 := by
  calc
    _ ≤ |u*a| := le_abs_self _
    _ = |u| * |a| := abs_mul _ _
    _ ≤ |u|/2 := by linarith [mul_le_mul_of_nonneg_left h (abs_nonneg u)]

theorem Sq.Has.bound (h : A.Has x y) (ha : A.Unit) (u v : ℝ) :
    u*(x-A.x)+v*(y-A.y) ≤ A.w u v := by
  have eq : u*(x-A.x)+v*(y-A.y) =
      (A.c*u+A.s*v)*(A.c*(x-A.x)+A.s*(y-A.y)) +
      (A.c*v-A.s*u)*(A.c*(y-A.y)-A.s*(x-A.x)) := by
    linear_combination -(u*(x-A.x)+v*(y-A.y))*ha.1
  rw [eq]
  unfold Sq.w
  linarith only [component (A.c*u+A.s*v) _ h.1,component (A.c*v-A.s*u) _ h.2]

theorem Sq.Inn.has (h : A.Inn x y) : A.Has x y := ⟨h.1.le,h.2.le⟩

private theorem strictCmp (u a : ℝ) (h : |a| < 1/2) (hu : u ≠ 0) : u*a < |u|/2 := by
  have hl := mul_lt_mul_of_pos_left h (abs_pos.mpr hu)
  rw [← abs_mul] at hl
  linarith [le_abs_self (u*a)]

theorem Sq.Inn.bound (h : A.Inn x y) (ha : A.Unit) (hn : u^2+v^2=1) :
    u*(x-A.x)+v*(y-A.y) < A.w u v := by
  have eq : u*(x-A.x)+v*(y-A.y) =
      (A.c*u+A.s*v)*(A.c*(x-A.x)+A.s*(y-A.y)) +
      (A.c*v-A.s*u)*(A.c*(y-A.y)-A.s*(x-A.x)) := by
    linear_combination -(u*(x-A.x)+v*(y-A.y))*ha.1
  rw [eq]
  unfold Sq.w
  by_cases h0 : A.c*u+A.s*v = 0
  · have h1 : A.c*v-A.s*u ≠ 0 := by
      intro hh
      have he := ha.frame u v
      rw [h0,hh,hn] at he
      norm_num at he
    linarith only [component (A.c*u+A.s*v) _ h.1.le,strictCmp _ _ h.2 h1]
  · linarith only [strictCmp _ _ h.1 h0,component (A.c*v-A.s*u) _ h.2.le]

theorem Sep.out (hs : Sep A B) (ha : A.Unit) (hb : B.Unit)
    (hp : A.Has x y) (ht : B.Inn x y) : False := by
  obtain ⟨u,v,hax,hs⟩ := hs
  have hn := hax.elim (fun h => h.norm ha) (fun h => h.norm hb)
  have h := ht.bound hb (show (-u)^2+(-v)^2=1 by simpa)
  rw [Sq.w_neg] at h
  unfold Along at hs
  linarith only [hs,h,hp.bound ha u v]

end Tn5
