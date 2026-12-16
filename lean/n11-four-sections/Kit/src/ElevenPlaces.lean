import ElevenProj
import ElevenSections

noncomputable section
namespace Domino.Eleven.Data
open Tn5
variable {a b : Sq} {x y : ℝ}

variable (d : Data)
def uO := d.ux 1 (d.L-1)
def vQ := d.vy (d.L-2) (d.L-1)
def n := d.vy 1 1
def m := d.vy (d.L-1) (d.L-2)
def uT (C : Sq) := d.ux (d.L-1) (C.y+1/2)
def vZ (C : Sq) := d.vy (d.L-1) (C.y-1/2)
-- Only the signs of three tilts select the lines. The fourth is always V=n.
def alpha (P : Sq) : ℝ := if 0 ≤ d.tau P then 0.91 else 1.13
def mu (G : Sq) : ℝ := if 0 ≤ d.tau G then 2.49 else 2.87
def lam (K : Sq) : ℝ := if 0 ≤ d.tau K then 1.975 else 1.86

theorem ell_cube : d.ell^3 ≤ 1.665 := by
  have e : d.ell ≤ 1.185 := (div_le_iff₀ d.sp).mpr (by linarith only [d.rc.2,d.rs.1])
  exact le_trans (pow_le_pow_left₀ (div_pos d.cp d.sp).le e 3) (by norm_num)

theorem ell_id : d.ell*d.s=d.c := div_mul_cancel₀ _ d.sp.ne'

theorem boundsOQ : 2.620 ≤ d.uO ∧ d.uO ≤ 2.621 ∧ 0.986 ≤ d.vQ ∧ d.vQ ≤ 0.988 := by
  have a := prod d.rc d.rL (by norm_num) (by norm_num)
  have b := prod d.rs d.rL (by norm_num) (by norm_num)
  unfold uO ux vQ vy
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a.1,a.2,b.1,b.2,d.rc.1,d.rc.2,d.rs.1,d.rs.2]

theorem boundsNM : 0.118 ≤ d.n ∧ d.n ≤ 0.119 ∧ -0.423 ≤ d.m ∧ d.m ≤ -0.422 := by
  have a := prod d.rc d.rL (by norm_num) (by norm_num)
  have b := prod d.rs d.rL (by norm_num) (by norm_num)
  unfold n m vy
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a.1,a.2,b.1,b.2,d.rc.1,d.rc.2,d.rs.1,d.rs.2]

theorem boundsTZ {C : Sq} (l : 1.32≤C.y) (r : C.y≤1.37) :
    3.37 ≤ d.uT C ∧ -(d.vZ C) ≤ 1.231 := by
  have a := prod d.rc d.rL (by norm_num) (by norm_num)
  have b := prod d.rs d.rL (by norm_num) (by norm_num)
  have e := prod d.rc ⟨l,r⟩ (by norm_num) (by norm_num)
  have f := prod d.rs ⟨l,r⟩ (by norm_num) (by norm_num)
  unfold uT vZ ux vy
  refine ⟨?_,?_⟩ <;> linarith only [a.1,a.2,b.1,b.2,e.1,e.2,f.1,f.2,d.rc.1,d.rc.2,d.rs.1,d.rs.2]

theorem choices (a : Sq) :
    (0.91 ≤ d.alpha a ∧ d.alpha a ≤ 1.13) ∧
    (2.49 ≤ d.mu a ∧ d.mu a ≤ 2.87) ∧
    (1.86 ≤ d.lam a ∧ d.lam a ≤ 1.975) := by
  by_cases t : 0 ≤ d.tau a <;> norm_num [alpha,mu,lam,t]

theorem balance (G P : Sq) :
    let g := d.shifts G d.u d.v
    g.B (d.mu G) ≤ g.B d.uO ∧
      g.B (d.mu G)+d.ell^3*g.A (d.alpha P) ≤ g.B d.uO+d.ell^3*g.A d.vQ := by
  obtain ⟨a,b,c,e⟩ := d.boundsOQ
  obtain ⟨u,v⟩ := (d.choices P).1
  have p := (pow_pos (show 0 < d.ell from div_pos d.cp d.sp) 3).le
  have lo := mul_le_mul_of_nonneg_left
    (show -0.078 ≤ d.alpha P-d.vQ by linarith only [u,e]) p
  have hi := mul_le_mul_of_nonneg_left
    (show d.alpha P-d.vQ ≤ 0.144 by linarith only [v,c]) p
  dsimp only [shifts,Move.B,Move.A,mu]
  split
  · rename_i t
    have w : 2.49-d.uO-d.ell^3*(d.alpha P-d.vQ) ≤ 0 := by
      linarith only [a,lo,d.ell_cube]
    constructor <;> linarith only [mul_nonpos_of_nonpos_of_nonneg w t,
      mul_nonpos_of_nonpos_of_nonneg (show 2.49-d.uO ≤ 0 by linarith only [a]) t]
  · rename_i t
    have w : 0 ≤ 2.87-d.uO-d.ell^3*(d.alpha P-d.vQ) := by
      linarith only [b,hi,d.ell_cube]
    have neg := le_of_not_ge t
    constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos w neg,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2.87-d.uO by linarith only [b]) neg]

end Domino.Eleven.Data
