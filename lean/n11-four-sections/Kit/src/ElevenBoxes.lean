import ElevenPose
noncomputable section
namespace Domino.Eleven.Data
open Tn5
variable (d : Data)

/-- The last two exact unit steps are anchored at the far wall.
    All other entries only need the order of the ticks. -/
def tick (k : Nat) := (k:ℝ)/1000 + if 1877 ≤ k then d.L-3.877 else 0

theorem tick_mono {i j : Nat} (h : i≤j) : d.tick i ≤ d.tick j := by
  have e : (i:ℝ) ≤ j := Nat.cast_le.mpr h
  unfold tick
  split_ifs <;> first | omega | linarith only [e,d.rL.1]

structure Panel where
  l : Nat
  r : Nat
  b : Nat
  t : Nat

/-- Bounds on the four outer faces, in pose order. -/
def panel : Fin 11 → Panel :=
 ![⟨0,1000,2877,3877⟩, ⟨0,1000,0,1000⟩, ⟨2877,3877,840,1850⟩,
   ⟨1877,2877,2877,3877⟩, ⟨2877,3877,2877,3877⟩, ⟨2877,3877,1877,2877⟩,
   ⟨730,2170,1880,3330⟩, ⟨1470,2910,1190,2630⟩, ⟨0,1420,1220,2660⟩,
   ⟨720,2160,530,1980⟩, ⟨1620,3060,0,1420⟩]

/- The centre coordinates are linear in c, s, L, Y and these seven products. -/
set_option maxHeartbeats 2500000 in
theorem windows (i : Fin 11) :
    d.tick (panel i).l ≤ (d.pose i).x-(d.pose i).h ∧
    (d.pose i).x+(d.pose i).h ≤ d.tick (panel i).r ∧
    d.tick (panel i).b ≤ (d.pose i).y-(d.pose i).h ∧
    (d.pose i).y+(d.pose i).h ≤ d.tick (panel i).t := by
  by_cases flat : i<6
  · fin_cases i <;> try exact absurd flat (by decide)
    all_goals simp [panel,tick,pose,Sq.h,upright]
    all_goals repeat' constructor
    all_goals linarith only [d.rL.1,d.ry.1,d.ry.2]
  have cc := prod d.rc d.rc (by norm_num) (by norm_num)
  have cs := prod d.rc d.rs (by norm_num) (by norm_num)
  have ss := prod d.rs d.rs (by norm_num) (by norm_num)
  have cv := prod d.rc d.rv (by norm_num) (by norm_num)
  have sv := prod d.rs d.rv (by norm_num) (by norm_num)
  have ck := prod d.rc d.rk (by norm_num) (by norm_num)
  have sk := prod d.rs d.rk (by norm_num) (by norm_num)
  have l := d.left
  have b := d.bottom
  simp [pose,tilted,W,u,z] at l b
  fin_cases i <;> try exact (flat (by decide)).elim
  all_goals simp [panel,tick,pose,Sq.h,tilted,abs_of_pos d.sp,u,z,Dm]
  all_goals repeat' constructor
  all_goals linarith only [cc.1,cc.2,cs.1,cs.2,ss.1,ss.2,cv.1,cv.2,sv.1,sv.2,
    ck.1,ck.2,sk.1,sk.2,d.rc.1,d.rc.2,d.rs.1,d.rs.2,d.rL.1,d.rL.2,l,b]

end Domino.Eleven.Data
