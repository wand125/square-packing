import ElevenPose

noncomputable section
/-!
The centre shifts a,b include the angle-dependent shear. Each f below
records the two intercepts and the tangent of the change of orientation.
-/
namespace Domino.Eleven

structure Move where
  a : ℝ
  b : ℝ
  t : ℝ

def Move.A (f : Move) (z : ℝ) := f.a - z*f.t
def Move.B (f : Move) (z : ℝ) := f.b + z*f.t
def Move.cost (f : Move) := (Real.sqrt (1+f.t^2) - 1)/2
def fixed : Move := ⟨0,0,0⟩

theorem Move.nonneg (f : Move) : 0 ≤ f.cost := by
  unfold Move.cost
  have h := Real.sqrt_nonneg (1+f.t^2)
  have a := Real.sq_sqrt (show 0 ≤ 1+f.t^2 by positivity)
  nlinarith only [h,a,sq_nonneg f.t]

theorem Move.straight (f : Move) (h : f.cost ≤ 0) : f.t=0 := by
  have a : f.cost = 0 := le_antisymm h f.nonneg
  have b := Real.sq_sqrt (show 0 ≤ 1+f.t^2 by positivity)
  unfold Move.cost at a
  rw [show Real.sqrt (1+f.t^2)=1 by linarith only [a]] at b
  nlinarith only [b]

open Tn5

structure Band (A : Sq) (x X y Y t T : ℝ) : Prop where
  xl : x ≤ A.x
  xh : A.x ≤ X
  yl : y ≤ A.y
  yh : A.y ≤ Y
  tl : t*A.c ≤ A.s
  th : A.s ≤ T*A.c

def close (a b : Sq) := Band a (b.x-0.05) (b.x+0.05) (b.y-0.05) (b.y+0.05) (-0.05) 0.05

structure Near (d : Data) (S : Fin 11 → Sq) : Prop where
  f : Family d.L d.L S
  A : close (S 0) (d.pose 0)
  B : close (S 1) (d.pose 1)
  C : Band (S 2) 3.35 3.378 1.32 1.37 (-0.05) 0.05
  D : close (S 3) (d.pose 3)
  E : close (S 4) (d.pose 4)
  F : Band (S 5) 3.35 3.378 2.34 2.39 (-0.05) 0.05
  G : Band (S 6) 1.439 1.47 2.58 2.62 0.79 0.93
  I : Band (S 7) 2.182 2.202 1.90 1.93 0.80 0.87
  P : Band (S 8) 0.70 0.72 1.91 1.96 0.769 0.92
  J : Band (S 9) 1.43 1.46 1.23 1.27 0.75 0.88
  K : Band (S 10) 2.32 2.39 0.694 0.730 0.68 0.95

def dx (a : Sq) (x y : ℝ) := a.c*(x-a.x)+a.s*(y-a.y)
def dy (a : Sq) (x y : ℝ) := a.c*(y-a.y)-a.s*(x-a.x)

/-- The closed axis-aligned square of half-width 1-h lies in the tile.
    Contact with a non-interior point forces h = 1/2. -/
theorem exterior {a : Sq} {x y r : ℝ} (u : a.Unit) (o : ¬a.Inn x y)
    (l : |x-a.x| ≤ r) (k : |y-a.y| ≤ r) :
    1 ≤ r+a.h ∧ (r+a.h ≤ 1 → a.h=1/2) := by
  have side : 1/2 ≤ 2*a.h*r := by
    by_contra! h
    apply o
    have bound {p q : ℝ} (i : |p| ≤ r) (j : |q| ≤ r) :
        |a.c*p| + |a.s*q| < 1/2 := by
      rw [abs_mul,abs_mul,abs_of_pos u.c_pos]
      unfold Sq.h at h
      linarith only [h,mul_le_mul_of_nonneg_left i u.c_nonneg,
        mul_le_mul_of_nonneg_left j (abs_nonneg a.s)]
    exact ⟨(abs_add_le _ _).trans_lt (bound l k),(abs_sub _ _).trans_lt (bound k l)⟩
  have pos : 0 < a.h := by linarith only [u.h_lo]
  refine ⟨le_of_mul_le_mul_left ?_ pos,fun h => ?_⟩
  · nlinarith only [side,sq_nonneg (a.h-1/2)]
  have sq : (a.h-1/2)^2 ≤ 0 := by linarith only [side,mul_le_mul_of_nonneg_left h pos.le]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm sq (sq_nonneg _)))


/-- In particular, the same inner region works uniformly in every frame. -/
theorem point28 {a : Sq} {x y : ℝ} (u : a.Unit) (l : |x-a.x| ≤ 0.28)
    (r : |y-a.y| ≤ 0.28) : a.Inn x y := by
  by_contra k
  have e := (exterior u k l r).1
  have h := u.h_hi
  unfold Tn5.k at h
  linarith only [h,e,sq_nonneg (Real.sqrt 2-1.44),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

structure Six (d : Data) (S : Fin 11 → Sq) : Prop where
  go_ : 1/2 ≤ dy (S 6) 1 (d.L-1)
  gq : 1/2 ≤ dx (S 6) (d.L-2) (d.L-1)
  nj : dx (S 9) 1 1 ≤ -(1/2)
  im : 1/2 ≤ dx (S 7) (d.L-1) (d.L-2)
  ti : dy (S 7) (d.L-1) ((S 2).y+1/2) ≤ -(1/2)
  kz : 1/2 ≤ dx (S 10) (d.L-1) ((S 2).y-1/2)

structure Core (d : Data) (S : Fin 11 → Sq) : Prop where
  C : (S 2).y = d.Y+1/2
  G : S 6 = d.pose 6
  I : S 7 = d.pose 7
  P : S 8 = d.pose 8
  J : S 9 = d.pose 9
  K : S 10 = d.pose 10

set_option maxHeartbeats 1400000 in
/-- The line at N gives I.t ≤ 0. One common K-J-P section then suffices.
    The two wall estimates are only invoked in the indicated order. -/
theorem single {G I P J K : Move} {l O Q n m T Z L α μ z : ℝ}
    (a : 0 < l) (mn : m < n) (mt : μ ≤ T)
    (balance : G.B μ ≤ G.B O ∧ G.B μ+l^3*G.A α ≤ G.B O+l^3*G.A Q)
    (go : G.B O ≤ 0) (gq : G.A Q ≤ 0)
    (nj : 0 ≤ J.A n) (im : I.A m ≤ 0)
    (ti : l*z ≤ I.B T) (kz : K.A Z ≤ z)
    (wallK : z ≤ 0 → K.A Z ≤ z → 0 ≤ K.A Z+l*K.B L)
    (wallP : 0 ≤ P.B L → P.B L ≤ l*P.A α)
    (pg : P.A α+P.cost+G.cost ≤ G.A α)
    (ig : I.B μ+I.cost+G.cost ≤ G.B μ)
    (kj : K.B L+K.cost+J.cost ≤ J.B L)
    (jp : J.B L+J.cost+P.cost ≤ P.B L)
    (ji : J.A n+J.cost+I.cost ≤ I.A n) :
    z=0 ∧ G=fixed ∧ I=fixed ∧ P=fixed ∧ J=fixed ∧ K=fixed := by
  have tilt : I.t ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr mn)
    unfold Move.A at nj im ji
    linarith only [nj,im,ji,I.nonneg,J.nonneg]
  have top : l*z+I.cost+G.cost ≤ G.B μ := by
    unfold Move.B at ti ig ⊢
    linarith only [ti,ig,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr mt) tilt]
  have low : z ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ a
    linarith only [top,balance.1,go,I.nonneg,G.nonneg]
  have dk := wallK low kz
  have k0 : 0 ≤ K.B L := by
    apply nonneg_of_mul_nonneg_right _ a
    linarith only [low,kz,dk]
  have lp := wallP (by linarith only [k0,kj,jp,J.nonneg,K.nonneg,P.nonneg])
  have b := pow_pos a 2
  have e := (pow_pos a 3).le
  have total : I.cost+G.cost+l^2*(P.cost+2*J.cost+K.cost) ≤ 0 := by
    linarith only [top,balance.2,go,mul_nonpos_of_nonneg_of_nonpos e gq,
      mul_le_mul_of_nonneg_left kz a.le,mul_nonneg a.le dk,
      mul_le_mul_of_nonneg_left kj b.le,mul_le_mul_of_nonneg_left jp b.le,
      mul_le_mul_of_nonneg_left lp b.le,mul_le_mul_of_nonneg_left pg e,
      mul_nonneg e (add_nonneg P.nonneg G.nonneg)]
  have tail : P.cost+2*J.cost+K.cost ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ b
    linarith only [total,I.nonneg,G.nonneg]
  have igSum : I.cost+G.cost ≤ 0 := by
    have pos : 0 ≤ P.cost+2*J.cost+K.cost := by linarith only [P.nonneg,J.nonneg,K.nonneg]
    linarith only [total,mul_nonneg b.le pos]
  have i := I.straight (by linarith only [igSum,G.nonneg])
  have g := G.straight (by linarith only [igSum,I.nonneg])
  have p := P.straight (by linarith only [tail,J.nonneg,K.nonneg])
  have j := J.straight (by linarith only [tail,P.nonneg,K.nonneg])
  have k := K.straight (by linarith only [tail,P.nonneg,J.nonneg])
  simp only [Move.A, Move.B, Move.cost,g,p,k,i,j,mul_zero,add_zero,sub_zero,
    zero_pow (by decide : (2:ℕ)≠0),Real.sqrt_one,sub_self,zero_div]
    at go gq nj im ti kz lp dk pg ig kj jp ji k0
  have am : P.a ≤ 0 := pg.trans gq
  have ps := lp.trans (mul_nonpos_of_nonneg_of_nonpos a.le am)
  have kp := mul_nonpos_of_nonneg_of_nonpos a.le (kj.trans (jp.trans ps))
  have ze : z = 0 := le_antisymm low (by linarith only [dk,kz,kp])
  rw [ze,mul_zero] at ti
  have pp := nonneg_of_mul_nonneg_right (k0.trans (kj.trans (jp.trans lp))) a
  refine ⟨ze,?_,?_,?_,?_,?_⟩
  all_goals
    cases G; cases I; cases J; cases K; cases P
    simp only [fixed,Move.mk.injEq] at *
    exact ⟨by linarith, by linarith, by assumption⟩

end Domino.Eleven
