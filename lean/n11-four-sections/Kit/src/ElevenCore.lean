import ElevenPlaces

noncomputable section
namespace Domino.Eleven.Data
open Tn5
variable {a b : Sq} {x y : ℝ}

variable (d : Data)
theorem desc (a : Sq) :
    d.c*d.U a - d.s*d.V a = a.x ∧ d.s*d.U a + d.c*d.V a = a.y := by
  unfold U V
  constructor
  · linear_combination a.x*d.circle
  linear_combination a.y*d.circle

theorem A_id (h : Angle a) (x y u v : ℝ) :
    (d.shifts a u v).A (d.vy x y) + d.rad a*dx a x y=d.ux x y-u := by
  rw [(h.transform d x y).1]
  simp only [shifts,Move.A]
  ring

theorem B_id (h : Angle a) (x y u v : ℝ) :
    (d.shifts a u v).B (d.ux x y) + d.rad a*dy a x y=d.vy x y-v := by
  rw [(h.transform d x y).2]
  simp only [shifts,Move.B]
  ring

theorem height (a : Sq) (t : ℝ) (h : 1/2 ≤ t) : 1/2 ≤ d.rad a*t := by
  linarith only [mul_le_mul_of_nonneg_left h (d.rad_pos a).le,d.rad_min a]

theorem depth (a : Sq) (t : ℝ) (h : t ≤ -(1/2)) : d.rad a*t ≤ -(1/2) := by
  linarith only [mul_le_mul_of_nonneg_left h (d.rad_pos a).le,d.rad_min a]

def extra (C : Sq) := d.s*(C.y-1/2-d.Y)
theorem extra_lin (C : Sq) : d.ell*d.extra C=d.c*(C.y-1/2-d.Y) := by
  unfold extra
  rw [← mul_assoc,ell_id]

end Domino.Eleven.Data

namespace Domino.Eleven
open Tn5
variable {d : Data} {S : Fin 11 → Sq} (h : Near d S)
include h

set_option maxHeartbeats 1300000 in
/-- After I bounds the height of C, the bottom wall pays at the common line. -/
theorem Near.wallK (low : d.extra (S 2) ≤ 0)
    (kz : (d.shifts (S 10) d.k (d.z-1)).A (d.vZ (S 2)) ≤ d.extra (S 2)) :
    0 ≤ (d.shifts (S 10) d.k (d.z-1)).A (d.vZ (S 2)) +
      d.ell*(d.shifts (S 10) d.k (d.z-1)).B (d.lam (S 10)) := by
  have ky := (h.a10.width d).trans (h.f.inside 10).2.2.1
  have price : 0 ≤ d.tau (S 10)*(d.delta (S 10)+d.c*d.lam (S 10)
      -(S 10).x-d.s*d.vZ (S 2)) := by
    unfold Data.lam
    split
    · rename_i t
      apply mul_nonneg t
      have vz : d.vZ (S 2) ≤ -1.21 := by
        unfold Data.extra at low
        have w := nonpos_of_mul_nonpos_right low d.sp
        unfold Data.vZ Data.vy
        linarith only [mul_le_mul_of_nonneg_left (show (S 2).y-1/2 ≤ 0.845 by
          linarith only [w,d.ry.2]) d.cp.le, d.rc.2,d.rs.1,
          mul_le_mul_of_nonneg_left (show 2.87708 ≤ d.L-1 by linarith only [d.rL.1]) d.sp.le]
      have v : 0.198 ≤ d.V (S 10)-d.vZ (S 2) := by
        linarith only [vz,(d.proj h.K (by norm_num) (by norm_num)).2.2.1]
      have u : d.U (S 10) ≤ d.k-0.198*d.tau (S 10) := by
        simp only [Data.shifts,Move.A] at kz
        linarith only [low,kz,mul_le_mul_of_nonneg_right v t]
      have x : (S 10).x ≤ 2.344-0.29*d.tau (S 10) := by
        unfold Data.U at u
        unfold Data.W at ky
        linarith only [t,u,ky,d.rk.2,d.rc.1,d.rs.1,
          mul_le_mul_of_nonneg_left (h.a10.dk d).1 t,
          mul_le_mul_of_nonneg_right d.rc.1 (show 0 ≤ (S 10).x by linarith only [h.K.xl]),
          mul_le_mul_of_nonneg_right d.rs.1 (show 0 ≤ (S 10).y by linarith only [h.K.yl])]
      unfold Data.delta
      linarith only [x,d.rc.1,d.rs.1,d.rs.2,(h.a10.ta d).2,mul_le_mul_of_nonneg_left vz d.sp.le]
    · rename_i t
      apply mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge t)
      have vz := (d.boundsTZ h.C.yl h.C.yh).2
      linarith only [(h.a10.dk d).2,d.rc.2,d.rs.2,h.K.xl,mul_le_mul_of_nonneg_left vz d.sp.le]
  have bottom : d.s*d.k+d.c*(d.z-1)=d.W := d.bottom
  obtain ⟨x,y⟩ := d.desc (S 10)
  apply le_of_mul_le_mul_right _ d.sp
  rw [zero_mul,add_mul,mul_right_comm d.ell _ d.s,d.ell_id]
  simp only [Data.shifts,Move.A,Move.B]
  linarith only [price,bottom,ky,y,congrArg (fun a : ℝ => d.tau (S 10)*a) x]

set_option maxHeartbeats 1300000 in
/-- The same line supplies a new lower bound for the height of P. -/
theorem Near.wallP (p : 0 ≤ (d.shifts (S 8) (d.u-1) (d.z+1)).B (d.lam (S 10))) :
    (d.shifts (S 8) (d.u-1) (d.z+1)).B (d.lam (S 10)) ≤
    d.ell*(d.shifts (S 8) (d.u-1) (d.z+1)).A (d.alpha (S 8)) := by
  have px := (h.a8.width d).trans (h.f.inside 8).1
  have lamp := (d.choices (S 10)).2.2
  have price : 0 ≤ d.tau (S 8)*(d.delta (S 8)+(S 8).y
      -d.c*d.alpha (S 8)-d.s*d.lam (S 10)) := by
    unfold Data.alpha
    split
    · rename_i t
      apply mul_nonneg t
      have hi : d.tau (S 8) ≤ 0.045 := by
        obtain ⟨a,b⟩ := h.a8.coords d
        have v := mul_le_mul_of_nonneg_left h.P.th (d.rad_pos (S 8)).le
        linarith only [v,a,b,d.rs.1,d.rc.2,mul_le_mul_of_nonneg_right d.rs.1 t,
          mul_le_mul_of_nonneg_right d.rc.1 t,t]
      have u : -0.208 ≤ d.U (S 8)-d.lam (S 10) := by
        linarith only [(d.proj h.P (by norm_num) (by norm_num)).1,lamp.2]
      have y : 1.928 ≤ (S 8).y := by
        have b : 0.7046 ≤ (S 8).x := by
          unfold Data.W at px
          linarith only [px,d.rc.1,d.rs.1,mul_le_mul_of_nonneg_left (h.a8.dk d).1 t,t]
        simp only [Data.shifts,Move.B,Data.V,Data.z] at p
        linarith only [p,hi,d.rc.1,d.rs.1,mul_le_mul_of_nonneg_right u t,
          mul_le_mul_of_nonneg_left b d.sp.le,
          mul_le_mul_of_nonneg_right d.rc.2 (show 0 ≤ (S 8).y by linarith only [h.P.yl])]
      unfold Data.delta
      linarith only [y,d.rc.1,d.rc.2,d.rs.2,hi,mul_le_mul_of_nonneg_left lamp.2 d.sp.le]
    · rename_i t
      apply mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge t)
      linarith only [(h.a8.dk d).2,d.rc.1,d.rs.1,h.P.yh,mul_le_mul_of_nonneg_left lamp.1 d.sp.le]
  have left : d.c*(d.u-1)-d.s*(d.z+1)=d.W := d.left
  obtain ⟨x,y⟩ := d.desc (S 8)
  apply le_of_mul_le_mul_right _ d.sp
  rw [mul_right_comm d.ell _ d.s,d.ell_id]
  simp only [Data.shifts,Move.A,Move.B]
  linarith only [price,left,px,x,congrArg (fun a : ℝ => d.tau (S 8)*a) y]

set_option maxHeartbeats 2100000 in
/-- Six near-upright neighbours and two walls. Five comparisons on four lines. -/
theorem Near.all (s : Six d S) :
    d.extra (S 2)=0 ∧ d.shifts (S 6) d.u d.v=fixed ∧
    d.shifts (S 7) (d.u+d.c-d.s) (d.v-1)=fixed ∧
    d.shifts (S 8) (d.u-1) (d.z+1)=fixed ∧ d.shifts (S 9) d.Dm d.z=fixed ∧
    d.shifts (S 10) d.k (d.z-1)=fixed := by
  obtain ⟨l6,r6,b6,w6⟩ := d.proj h.G (by norm_num) (by norm_num)
  obtain ⟨l7,r7,b7,w7⟩ := d.proj h.I (by norm_num) (by norm_num)
  obtain ⟨l8,r8,b8,w8⟩ := d.proj h.P (by norm_num) (by norm_num)
  obtain ⟨l9,r9,b9,w9⟩ := d.proj h.J (by norm_num) (by norm_num)
  obtain ⟨l10,r10,b10,w10⟩ := d.proj h.K (by norm_num) (by norm_num)
  have al := (d.choices (S 8)).1
  have mu := (d.choices (S 6)).2.1
  have lamp := (d.choices (S 10)).2.2
  refine single (m:=d.m) (n:=d.n) (T:=d.uT (S 2)) (Z:=d.vZ (S 2)) (L:=d.lam (S 10))
    (l:=d.ell) (O:=d.uO) (Q:=d.vQ) (α:=d.alpha (S 8)) (μ:=d.mu (S 6))
    (div_pos d.cp d.sp) ?_ ?_ (d.balance (S 6) (S 8)) ?_ ?_ ?_ ?_ ?_ ?_ h.wallK h.wallP ?_ ?_ ?_ ?_ ?_
  · linarith only [d.boundsNM.1,d.boundsNM.2.2.2]
  · linarith only [mu.2,(d.boundsTZ h.C.yl h.C.yh).1]
  · have a := d.B_id h.a6 1 (d.L-1) d.u d.v
    have b := d.height (S 6) _ s.go_
    simp only [Data.uO, Data.ux, Data.vy, Data.u, Data.v] at a ⊢
    linarith only [a,b]
  · have a := d.A_id h.a6 (d.L-2) (d.L-1) d.u d.v
    have b := d.height (S 6) _ s.gq
    simp only [Data.vQ, Data.ux, Data.vy, Data.u, Data.v] at a ⊢
    linarith only [a,b,d.top]
  · have a := d.A_id h.a9 1 1 d.Dm d.z
    have b := d.depth (S 9) _ s.nj
    simp only [Data.n, Data.ux, Data.vy, Data.Dm, Data.z] at a ⊢
    linarith only [a,b]
  · have a := d.A_id h.a7 (d.L-1) (d.L-2) (d.u+d.c-d.s) (d.v-1)
    have b := d.height (S 7) _ s.im
    simp only [Data.m, Data.ux, Data.vy, Data.u, Data.v] at a ⊢
    linarith only [a,b,d.top]
  · have a := d.B_id h.a7 (d.L-1) ((S 2).y+1/2) (d.u+d.c-d.s) (d.v-1)
    have b := d.depth (S 7) _ s.ti
    rw [Data.extra_lin]
    simp only [Data.uT, Data.ux, Data.vy, Data.u, Data.v] at a ⊢
    linarith only [a,b,d.point,d.top]
  · have a := d.A_id h.a10 (d.L-1) ((S 2).y-1/2) d.k (d.z-1)
    have b := d.height (S 10) _ s.kz
    simp only [Data.vZ, Data.ux, Data.vy, Data.k, Data.z, Data.extra] at a ⊢
    linarith only [a,b]
  · refine Data.cut_u (z:=d.alpha (S 8)) h.a8 h.a6 (h.f.sep 8 6 (by decide)) ?_ (by ring)
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
      linarith only [b8,w8,b6,w6,r8,l6,al.1,al.2]
  · refine Data.cut_v (z:=d.mu (S 6)) h.a7 h.a6 (h.f.sep 7 6 (by decide)) ?_ (by ring)
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
      linarith only [l7,r7,l6,r6,w7,b6,mu.1,mu.2]
  · refine Data.cut_v (z:=d.lam (S 10)) h.a10 h.a9 (h.f.sep 10 9 (by decide)) ?_ (by ring)
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
      linarith only [l10,r10,l9,r9,w10,b9,lamp.1,lamp.2]
  · refine Data.cut_v (z:=d.lam (S 10)) h.a9 h.a8 (h.f.sep 9 8 (by decide)) ?_ (by ring)
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
      linarith only [l9,r9,l8,r8,w9,b8,lamp.1,lamp.2]
  · refine Data.cut_u (z:=d.n) h.a9 h.a7 (h.f.sep 9 7 (by decide)) ?_ (by unfold Data.u Data.Dm; ring)
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
      linarith only [b9,w9,b7,w7,r9,l7,d.boundsNM.1,d.boundsNM.2.1]

end Domino.Eleven

namespace Domino.Eleven
open Tn5
variable {d : Data} {a : Sq} {u v : ℝ}

theorem unmoved (ang : Data.Angle a) (has : d.shifts a u v=fixed) :
    a=d.tilted u v := by
  have t : d.tau a=0 := congrArg Move.t has
  obtain ⟨c,s⟩ := ang.zero d t
  have l : d.U a-u+d.tau a*d.V a=0 := congrArg Move.a has
  have r : d.V a-v-d.tau a*d.U a=0 := congrArg Move.b has
  rw [t,zero_mul,add_zero] at l
  rw [t,zero_mul,sub_zero] at r
  obtain ⟨i,j⟩ := d.desc a
  rw [sub_eq_zero.mp l,sub_eq_zero.mp r] at i j
  cases a
  simp only [Data.tilted,Sq.mk.injEq]
  exact ⟨i.symm,j.symm,c,s⟩

theorem core {S : Fin 11 → Sq} (h : Near d S) (a : Six d S) : Core d S := by
  obtain ⟨y,g,i,p,j,k⟩ := h.all a
  unfold Data.extra at y
  have q := (mul_eq_zero.mp y).resolve_left d.sp.ne'
  refine ⟨by linarith only [q],?_,?_,?_,?_,?_⟩
  · exact unmoved h.a6 g
  · exact unmoved h.a7 i
  · exact unmoved h.a8 p
  · exact unmoved h.a9 j
  exact unmoved h.a10 k

end Domino.Eleven
