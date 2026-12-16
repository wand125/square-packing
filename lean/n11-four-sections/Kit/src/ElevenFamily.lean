import ElevenBoxes

noncomputable section
namespace Domino.Eleven.Data
open Tn5
variable (d : Data)

theorem rising (x y : ℝ) : d.U (upright x y)=d.c*x+d.s*y := rfl
theorem rising' (u v : ℝ) : d.U (d.tilted u v)=u := (d.polar u v).1
theorem rise_side (x y : ℝ) : (upright x y).w d.c d.s=d.W := (d.base x y).2.1
theorem rise_side' (u v : ℝ) : (d.tilted u v).w d.c d.s=1/2 := (d.slope u v).2.1
theorem falling (x y : ℝ) : d.V (upright x y)=d.c*y-d.s*x := rfl
theorem falling' (u v : ℝ) : d.V (d.tilted u v)=v := (d.polar u v).2
theorem fall_side (x y : ℝ) : (upright x y).w (-d.s) d.c=d.W := (d.base x y).2.2
theorem fall_side' (u v : ℝ) : (d.tilted u v).w (-d.s) d.c=1/2 := (d.slope u v).2.2

/- Six mixed pairs and seven pairs between slanted pieces remain.
   Each witness records which of the two rotated coordinates separates the pair. -/
def tiltedPairs : List (Fin 11 × Fin 11 × Bool) :=
  [(6,0,false), (6,3,true), (1,9,true), (10,2,true), (2,7,false), (7,5,true),
   (8,6,true), (7,6,false), (10,9,false), (9,7,true), (9,8,false), (9,6,false), (10,7,false)]

set_option maxHeartbeats 1800000 in
theorem slanted (p : Fin 11 × Fin 11 × Bool) (h : p ∈ tiltedPairs) :
    Sep (d.pose p.1) (d.pose p.2.1) := by
  apply d.rotate (d.shape _) (d.shape _) p.2.2
  simp only [tiltedPairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [pose,rising,rising',rise_side,rise_side',falling,falling',fall_side,fall_side',
      u,v,z,k,Dm,W]
  all_goals linarith only [d.top,d.point,d.rc.1,d.rc.2,d.rs.1,d.rs.2,
    show 1.052≤d.c*(d.L-1)-d.s-1/2 from d.rv.1]

theorem meets (i : Fin 11) :
    (d.pose i).h ≤ (d.pose i).x ∧ (d.pose i).x+(d.pose i).h ≤ d.L ∧
    (d.pose i).h ≤ (d.pose i).y ∧ (d.pose i).y+(d.pose i).h ≤ d.L := by
  have ends : ∀ j, (panel j).r ≤ 3877 ∧ (panel j).t ≤ 3877 := by decide
  have begin_ : d.tick 0 = 0 := by norm_num [tick]
  have last : d.tick 3877 = d.L := by norm_num [tick]
  obtain ⟨l,r,b,t⟩ := d.windows i
  refine ⟨sub_nonneg.mp ?_,?_,sub_nonneg.mp ?_,?_⟩
  · rw [←begin_]
    exact (d.tick_mono (Nat.zero_le _)).trans l
  · exact r.trans ((d.tick_mono (ends i).1).trans last.le)
  · rw [←begin_]
    exact (d.tick_mono (Nat.zero_le _)).trans b
  exact t.trans ((d.tick_mono (ends i).2).trans last.le)

/- The panel order already separates 42 pairs, including boundary contacts. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem apart (i j : Fin 11) (lt : i<j) : Sep (d.pose i) (d.pose j) := by
  have routes : ∀ a b : Fin 11, a<b →
      (panel a).r ≤ (panel b).l ∨ (panel b).r ≤ (panel a).l ∨
      (panel a).t ≤ (panel b).b ∨ (panel b).t ≤ (panel a).b ∨
      ∃ u : Bool, (a,b,u) ∈ tiltedPairs ∨ (b,a,u) ∈ tiltedPairs := by decide
  obtain ⟨l,r,b,t⟩ := d.windows i
  obtain ⟨L,R,B,T⟩ := d.windows j
  rcases routes i j lt with h|h|h|h|⟨u,h|h⟩
  · exact axes (d.shape i) (d.shape j) true
      (by simp only [if_true]; linarith only [r,d.tick_mono h,L])
  · exact (axes (d.shape j) (d.shape i) true
      (by simp only [if_true]; linarith only [R,d.tick_mono h,l])).symm
  · exact axes (d.shape i) (d.shape j) false
      (by simp only [Bool.false_eq_true,if_false]; linarith only [t,d.tick_mono h,B])
  · exact (axes (d.shape j) (d.shape i) false
      (by simp only [Bool.false_eq_true,if_false]; linarith only [T,d.tick_mono h,b])).symm
  · exact d.slanted (i,j,u) h
  exact (d.slanted (j,i,u) h).symm

theorem family : Family d.L d.L d.pose where
  unit := d.shape
  inside := d.meets
  sep := by
    intro i j h
    rcases lt_or_gt_of_ne h with k|k
    · exact d.apart i j k
    exact (d.apart j i k).symm

end Domino.Eleven.Data
