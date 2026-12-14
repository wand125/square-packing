import EqBase
noncomputable section
namespace Domino.Equal
open Tn5 Independent101 Set
variable {ι : Type} {f : ι → Tile} {W Z : ℝ}

theorem as_family (h : Placed 1 W Z f) :
    ∃ S : ι → Sq, Family W Z S ∧ ∀ i, Frame (Independent101.center (f i)) (S i) := by
  choose g hg using fun i => (Independent101.center (f i)).normalize (unit_center (f i))
  have u (i) := (hg i).2
  have eq (i) : Wheel.square 1 (f i) = Square (g i) := by
    rw [Wheel.unit_square,tile_eq]
    ext p
    rw [mem_square (unit_center (f i)),mem_square (u i).1]
    exact ((hg i).1.has _ _).symm
  refine ⟨g,⟨u,?_,?_⟩,fun i => (hg i).1⟩
  · intro i
    have hb : ∀ x y, (g i).Has x y → (x,y) ∈ Box W Z := by
      intro x y ha
      apply h.1 i
      rw [eq]
      exact (mem_square (u i).1 (x,y)).mpr ha
    obtain ⟨l,x,hl,el⟩ := support_min (u i) 1 0
    obtain ⟨r,y,hr,er⟩ := support_min (u i) (-1) (-0)
    obtain ⟨w,b,hw,eb⟩ := support_min (u i) 0 1
    obtain ⟨s,t,hs,et⟩ := support_min (u i) (-0) (-1)
    rw [(u i).w1] at el
    rw [Sq.w_neg,(u i).w1] at er
    rw [(u i).w2] at eb
    rw [Sq.w_neg,(u i).w2] at et
    have ll : 0 ≤ l := (hb _ _ hl).1
    have rr : r ≤ W := (hb _ _ hr).2.1
    have bb : 0 ≤ b := (hb _ _ hw).2.2.1
    have tt : t ≤ Z := (hb _ _ hs).2.2.2
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  intro i j ne
  apply axis_of_disjoint (u i) (u j)
  rw [←eq,←eq]
  exact h.2 i j ne


theorem return_axis {A B X Y : Sq} {u v : ℝ} (f : Frame A X) (g : Frame B Y)
    (h : Along X Y u v) : Along A B u v := by
  unfold Along at *
  rwa [f.w,g.w,f.x,f.y,g.x,g.y] at h

theorem return_angle {A : Sq} {t : Tile} (f : Frame (Independent101.center t) A)
    (u : A.Unit) (c : A.c = Real.sqrt 2/2) (s : |A.s| = Real.sqrt 2/2) :
    |Real.cos t.angle| = |Real.sin t.angle| := by
  have w := f.w 1 0
  rw [u.w1] at w
  simp only [Sq.h,Independent101.center,Sq.w,c,s,mul_zero,mul_one,
    add_zero,zero_sub,abs_neg] at w
  have z : |Real.cos t.angle|+|Real.sin t.angle|=Real.sqrt 2 := by linarith
  have k := congrArg (fun x : ℝ => x^2) z
  nlinarith only [k, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    Real.cos_sq_add_sin_sq t.angle,sq_abs (Real.cos t.angle),sq_abs (Real.sin t.angle)]
end Domino.Equal
