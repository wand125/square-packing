import Mathlib.Topology.Order.IntermediateValue
import WallModel

noncomputable section
namespace Domino.Eleven

def poly (p : ℝ) : ℝ :=
  5*p^8 - 10*p^7 - 2*p^6 + 14*p^5 + 12*p^4 - 6*p^3 + 2*p^2 + 2*p - 1

def Root (p : ℝ) : Prop := 0.3657693 < p ∧ p < 0.3657694 ∧ poly p = 0

def side (p : ℝ) := (4+6*p)/(1+2*p-p^2)

theorem witness : ∃ p, Root p ∧ 0.365769307 ≤ p ∧ p ≤ 0.365769308 := by
  obtain ⟨p,⟨a,b⟩,h⟩ := intermediate_value_Icc
    (show (0.365769307:ℝ) ≤ 0.365769308 by norm_num)
    (show ContinuousOn poly _ by unfold poly; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (poly 0.365769307) (poly 0.365769308) by norm_num [Set.mem_Icc,poly])
  exact ⟨p,⟨by linarith only [a],by linarith only [b],h⟩,a,b⟩

theorem exists_root : ∃ p, Root p := by
  obtain ⟨p,h,_⟩ := witness
  exact ⟨p,h⟩

theorem increasing : StrictMonoOn poly (Set.Icc 0.36 0.37) := by
  let g := fun x v : ℝ => 5*x^8 + (10*x^5+12*x^4)*v + 2*x^5 + x^2*(12*(x-1/4)^2+5/4)
  have eq (x : ℝ) : poly x = g x (x-x^2) + 2*x - 1 := by unfold poly g; ring
  have aux {x y v w : ℝ} (a : 1/4 ≤ x) (b : x ≤ y) (c : 0 ≤ v) (d : v ≤ w) :
      g x v ≤ g y w := by
    have h := sub_nonneg.mpr a
    have i : 0 ≤ x := by linarith only [a]
    have iy : 0 ≤ y := i.trans b
    unfold g
    gcongr
  intro x l y r t
  have a : 1/4 ≤ x := by linarith only [l.1]
  have b : 0 ≤ x-x^2 := by
    linarith only [mul_nonneg (show 0 ≤ x by linarith only [a]) (show 0 ≤ 1-x by linarith only [l.2])]
  have c : x-x^2 ≤ y-y^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr t.le) (show 0 ≤ 1-x-y by linarith only [l.2,r.2])]
  rw [eq x,eq y]
  linarith only [aux a t.le b c,t]

theorem unique {p q : ℝ} (a : Root p) (b : Root q) : p=q := by
  apply increasing.injOn
  · exact ⟨by linarith only [a.1], by linarith only [a.2.1]⟩
  · exact ⟨by linarith only [b.1], by linarith only [b.2.1]⟩
  exact a.2.2.trans b.2.2.symm

structure Data where
  c : ℝ
  s : ℝ
  L : ℝ
  Y : ℝ
  circle : c^2+s^2=1
  top : L*(c+s)=2+2*c+3*s
  point : c*Y=s
  contact : s*(c*(L-1)+s*Y-1/2)+c*(2*c-5/2)=(c+s)/2
  rc : 0.76399≤c ∧ c≤0.76401
  rs : 0.64521≤s ∧ s≤0.64523
  rL : 3.8770835≤L ∧ L≤3.8770836

theorem Root.tight {p : ℝ} (h : Root p) :
    0.365769307≤p ∧ p≤0.365769308 := by
  obtain ⟨q,f,t⟩ := witness
  rwa [unique h f]

set_option maxHeartbeats 1500000 in
def Root.data {p : ℝ} (h : Root p) : Data := by
  obtain ⟨l,r⟩ := h.tight
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.365769307) l 2
  have b := pow_le_pow_left₀ (show 0 ≤ p by linarith only [l]) r 2
  have n : 0<1+p^2 := by positivity
  have m : 0<1-p^2 := by linarith only [b]
  have g : 0<1+2*p-p^2 := by linarith only [b,l]
  refine ⟨(1-p^2)/(1+p^2),2*p/(1+p^2),side p,2*p/(1-p^2),?_,?_,?_,?_,?_,?_,?_⟩
  · field_simp
    ring
  · unfold side
    apply mul_left_cancel₀ g.ne'
    rw [← mul_assoc,mul_div_cancel₀ _ g.ne']
    field_simp
    ring
  · field_simp
  · have f := h.2.2
    unfold side
    unfold poly at f
    field_simp
    linear_combination 2*f
  · rw [le_div_iff₀ n,div_le_iff₀ n]
    constructor <;> linarith only [a,b,l,r]
  · rw [le_div_iff₀ n,div_le_iff₀ n]
    constructor <;> linarith only [a,b,l,r]
  unfold side
  rw [le_div_iff₀ g,div_le_iff₀ g]
  constructor <;> linarith only [a,b,l,r]

end Domino.Eleven

namespace Domino.Eleven.Data
open Tn5
variable (d : Data)
def W := (d.c+d.s)/2
def U (a : Sq) := d.c*a.x+d.s*a.y
def V (a : Sq) := d.c*a.y-d.s*a.x
def upright (x y : ℝ) : Sq := ⟨x,y,1,0⟩
def tilted (u v : ℝ) : Sq := ⟨d.c*u-d.s*v,d.s*u+d.c*v,d.c,d.s⟩

theorem cp : 0<d.c := by linarith only [d.rc.1]
theorem sp : 0<d.s := by linarith only [d.rs.1]

theorem up (x y : ℝ) : (upright x y).Unit := by norm_num [upright,Sq.Unit]
theorem tu (u v : ℝ) : (d.tilted u v).Unit :=
  ⟨d.circle,by simp only [tilted,abs_of_pos d.sp];linarith only [d.rc.1,d.rs.2]⟩

theorem polar (u v : ℝ) :
    d.U (d.tilted u v) = u ∧ d.V (d.tilted u v)=v := by
  unfold U V tilted
  dsimp
  constructor
  · linear_combination u*d.circle
  linear_combination v*d.circle

theorem base (x y : ℝ) :
    (upright x y).h = 1/2 ∧
    (upright x y).w d.c d.s=d.W ∧ (upright x y).w (-d.s) d.c=d.W := by
  simp [upright,Sq.h,Sq.w,abs_of_pos d.sp,abs_of_pos d.cp,W,add_comm]

theorem slope (u v : ℝ) :
    (d.tilted u v).h = d.W ∧
    (d.tilted u v).w d.c d.s=1/2 ∧ (d.tilted u v).w (-d.s) d.c=1/2 := by
  simp [tilted,Sq.h,Sq.w,W,abs_of_pos d.sp,
     show d.c*d.c+d.s*d.s=1 by linear_combination d.circle,
     show d.c*d.s-d.s*d.c=0 by ring,
     show -(d.c*d.s)+d.s*d.c=0 by ring]

theorem axes {a b : Sq} (ha : a.Unit) (hb : b.Unit) (n : Bool)
    (p : if n then a.h+b.h≤b.x-a.x else a.h+b.h≤b.y-a.y) :
    Sep a b := by
  cases n
  · apply SAT.along ha hb (show (0:ℝ)<0^2+1^2 by norm_num)
    unfold Along
    simpa [ha.w2,hb.w2] using p
  apply SAT.along ha hb (show (0:ℝ)<1^2+0^2 by norm_num)
  unfold Along
  simpa [ha.w1,hb.w1] using p

theorem rotate {a b : Sq} (ha : a.Unit) (hb : b.Unit) (n : Bool)
    (p : if n then a.w d.c d.s+b.w d.c d.s ≤ d.U b-d.U a
              else a.w (-d.s) d.c+b.w (-d.s) d.c ≤ d.V b-d.V a) :
    Sep a b := by
  unfold U V at p
  cases n
  · apply SAT.along ha hb (show 0<(-d.s)^2+d.c^2 by linarith only [d.circle])
    unfold Along
    simp only [Bool.false_eq_true,if_false] at p
    linarith only [p]
  apply SAT.along ha hb (show 0<d.c^2+d.s^2 by linarith only [d.circle])
  unfold Along
  simp only [if_true] at p
  linarith only [p]

def u := 3/2+2*d.s
def v := d.c*(d.L-1)-d.s-1/2
def z := 2*d.c-3/2
def k := d.c*(d.L-1)+d.s*d.Y-1/2
def Dm := d.c+d.s+1/2

def pose : Fin 11 → Sq :=
 ![upright (1/2) (d.L-1/2), upright (1/2) (1/2),
   upright (d.L-1/2) (d.Y+1/2), upright (d.L-3/2) (d.L-1/2),
   upright (d.L-1/2) (d.L-1/2), upright (d.L-1/2) (d.L-3/2),
   d.tilted d.u d.v, d.tilted (d.u+d.c-d.s) (d.v-1),
   d.tilted (d.u-1) (d.z+1), d.tilted d.Dm d.z, d.tilted d.k (d.z-1)]

theorem shape (i : Fin 11) : (d.pose i).Unit := by
  fin_cases i <;> simp [pose,up,tu]

theorem left : (d.pose 8).x=d.W := by
  change d.c*(d.u-1)-d.s*(d.z+1) = d.W
  unfold u z W
  ring

theorem bottom : (d.pose 10).y=d.W := by
  change d.s*d.k+d.c*(d.z-1)=d.W
  unfold k z W
  linarith only [d.contact]

theorem prod {x l h y a b : ℝ} (hx : l≤x ∧ x≤h) (hy : a≤y ∧ y≤b)
    (hl : 0≤l) (ha : 0≤a) : l*a ≤ x*y ∧ x*y ≤ h*b :=
  ⟨mul_le_mul hx.1 hy.1 ha (hl.trans hx.1),
   mul_le_mul hx.2 hy.2 (ha.trans hy.1) ((hl.trans hx.1).trans hx.2)⟩

theorem ry : 0.844≤d.Y ∧ d.Y≤0.845 := by
  constructor
  · apply le_of_mul_le_mul_left _ d.cp
    linarith only [d.point,d.rc.2,d.rs.1]
  apply le_of_mul_le_mul_left _ d.cp
  linarith only [d.point,d.rc.1,d.rs.2]

theorem cl : 2.198 ≤ d.c*(d.L-1) ∧ d.c*(d.L-1) ≤ 2.199 := by
  have b : 2.87708 ≤ d.L - 1 ∧ d.L - 1 ≤ 2.87709 :=
    ⟨by linarith only [d.rL.1],by linarith only [d.rL.2]⟩
  obtain ⟨l,h⟩ := prod d.rc b (by norm_num) (by norm_num)
  constructor <;> linarith only [l,h]

theorem rv : 1.052 ≤ d.v ∧ d.v ≤ 1.054 := by
  unfold v
  constructor <;> linarith only [d.cl.1,d.cl.2,d.rs.1,d.rs.2]

theorem rk : 2.242 ≤ d.k ∧ d.k ≤ 2.245 := by
  obtain ⟨l,h⟩ := prod d.rs d.ry (by norm_num) (by norm_num)
  unfold k
  constructor <;> linarith only [l,h,d.cl.1,d.cl.2]

end Domino.Eleven.Data
