import ElevenNear

noncomputable section
namespace Domino.Eleven.Corner
open Tn5

variable {a b : Sq} {d : Data} {S : Fin 11 → Sq}

/-- Bounds valid for every slanted square used in the six contacts. -/
structure Slant (a : Sq) : Prop where
  unit : a.Unit
  sl : 0.56 ≤ a.s
  sc : a.s ≤ a.c
  ch : a.c ≤ 0.83
  width : 0.69 ≤ a.h
  gap : a.c-a.s ≤ 0.28

structure Flat (a : Sq) : Prop where
  unit : a.Unit
  small : |a.s| ≤ 0.05
  cl : 0.998 ≤ a.c
  rise : 0.487*|a.s| ≤ a.h-1/2
  rate : 1-a.c ≤ 0.026*|a.s|

theorem slant (u : a.Unit) (h : 0.68*a.c ≤ a.s) : Slant a := by
  have pos : 0 ≤ a.s := by linarith only [h,u.c_pos]
  have cs := (le_abs_self _).trans u.2
  have z := pow_le_pow_left₀ (by linarith only [u.c_pos] : 0 ≤ 0.68*a.c) h 2
  have sl : 0.56 ≤ a.s := by nlinarith only [pos,u.1,z]
  have ch : a.c ≤ 0.83 := by nlinarith only [u.1,z]
  have gap : a.c-a.s ≤ 0.28 := by linarith only [sl,ch]
  refine ⟨u,sl,cs,ch,?_,gap⟩
  rw [Sq.h,abs_of_nonneg pos]
  have small := pow_le_pow_left₀ (sub_nonneg.mpr cs) gap 2
  nlinarith only [small,u.1,pos,u.c_pos]

theorem flat (u : b.Unit) (l : -0.05*b.c ≤ b.s) (r : b.s ≤ 0.05*b.c) :
    Flat b := by
  have small : |b.s| ≤ 0.05 := abs_le.mpr
    ⟨by linarith only [u.c_le,l],by linarith only [u.c_le,r]⟩
  have cl : 0.998 ≤ b.c := by
    nlinarith only [u.1,u.c_pos,sq_abs b.s,pow_le_pow_left₀ (abs_nonneg _) small 2]
  have rate : 1-b.c ≤ 0.026*|b.s| := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr cl) (sub_nonneg.mpr u.c_le),
      mul_le_mul_of_nonneg_left small (abs_nonneg b.s),u.1,sq_abs b.s,abs_nonneg b.s]
  exact ⟨u,small,cl,by unfold Sq.h; linarith only [rate],rate⟩

theorem refine_i (h : Slant a) (lo : 0.80*a.c ≤ a.s) (hi : a.s ≤ 0.87*a.c) :
    0.702 ≤ a.h ∧ 0.048 ≤ (a.c-a.s)/2 ∧ (a.c-a.s)/2 ≤ 0.079 := by
  have pos : 0 ≤ a.s := by linarith only [h.sl]
  have l : 0.75 ≤ a.c := by
    nlinarith only [h.unit.1,h.unit.c_pos,pow_le_pow_left₀ pos hi 2]
  have r : a.c ≤ 0.781 := by
    nlinarith only [h.unit.1,
       pow_le_pow_left₀ (by linarith only [l] : 0 ≤ 0.80*a.c) lo 2]
  have small : a.c-a.s ≤ 0.158 := by linarith only [lo,r]
  refine ⟨?_,by linarith only [hi,l],by linarith only [small]⟩
  rw [Sq.h,abs_of_nonneg pos]
  nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr h.sc) small 2,h.unit.1,l,pos]

theorem upright_of_zero (u : b.Unit) (s : b.s = 0) : b.c = 1 := by
  have z := u.1
  rw [s] at z
  nlinarith only [u.c_pos,z]

theorem same_pose {x y : ℝ} (u : b.Unit) (eqx : b.x = x) (eqy : b.y = y)
    (s : b.s = 0) : b = Data.upright x y := by
  have c := upright_of_zero u s
  cases b
  simp only at eqx eqy c s
  simp [Data.upright,eqx,eqy,c,s]

/-- A common lower bound on the required projection on any of the
    four edge normals, usable without division by either cosine. -/
def price (a b : Sq) := 1/2 + b.c*a.h - b.s*((a.c-a.s)/2)

theorem tilted_price (h : Slant a) : price a b ≤ 1/2+b.w a.c a.s := by
  have n : 0 ≤ a.s := by linarith only [h.sl]
  rw [price,Sq.h,abs_of_nonneg n,Sq.w]
  linarith only [le_abs_self (b.c*a.c+b.s*a.s), le_abs_self (b.c*a.s-b.s*a.c)]

theorem flat_price (h : Slant a) : price a b ≤ 1/2+a.w b.c b.s := by
  have n : 0 ≤ a.s := by linarith only [h.sl]
  rw [price,Sq.h,abs_of_nonneg n,Sq.w]
  linarith only [le_abs_self (a.c*b.c+a.s*b.s), neg_le_abs (a.c*b.s-a.s*b.c)]

theorem lost (h : Slant a) (k : Flat b) :
    a.h-0.16*|b.s| ≤ price a b-1/2 := by
  have upper : a.h ≤ 0.708 := by nlinarith only [h.unit.h_hi,k_pos,k_sq,h.width]
  have pos : 0 ≤ a.h := by linarith only [h.width]
  have e := mul_le_mul k.rate upper pos (by positivity : (0:ℝ) ≤ 0.026*|b.s|)
  have f := mul_le_mul (le_abs_self b.s) h.gap (sub_nonneg.mpr h.sc) (abs_nonneg _)
  unfold price
  linarith only [e,f,abs_nonneg b.s]

theorem price_lo (h : Slant a) (k : Flat b) : 1.18 ≤ price a b := by
  linarith only [lost h k,h.width,k.small]

/-- Directions for a separating line with either orientation. -/
def four (a : Sq) (x y p : ℝ) : Prop :=
  p ≤ a.c*x+a.s*y ∨ p ≤ a.c*y-a.s*x ∨
  p ≤ -(a.c*x+a.s*y) ∨ p ≤ -(a.c*y-a.s*x)

private theorem turn (a : Sq) (x y : ℝ) : a.w (-y) x = a.w x y := by
  unfold Sq.w
  rw [show a.c * -y + a.s*x = -(a.c*y-a.s*x) by ring,
      show a.c*x-a.s * -y = a.c*x+a.s*y by ring,abs_neg,add_comm]

private theorem directions {p u v : ℝ} (t : a.Unit) (k : p ≤ 1/2+b.w a.c a.s)
    (d : a.Axis u v) (r : Along a b u v) : four a (b.x-a.x) (b.y-a.y) p := by
  have w := t.w_lo t.1
  unfold Along at r
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (by linarith only [k,w,r])
  · rw [turn,turn] at r
    exact Or.inr (Or.inl (by linarith only [k,w,r]))
  · rw [Sq.w_neg,Sq.w_neg] at r
    exact Or.inr (Or.inr (Or.inl (by linarith only [k,w,r])))
  · rw [← neg_neg a.s,Sq.w_neg,Sq.w_neg,turn,turn] at r
    exact Or.inr (Or.inr (Or.inr (by linarith only [k,w,r])))

theorem four_or (h : Slant a) (k : Flat b) (g : Sep a b) :
    four a (b.x-a.x) (b.y-a.y) (price a b) ∨ four b (b.x-a.x) (b.y-a.y) (price a b) := by
  obtain ⟨u,v,o,r⟩ := g
  rcases o with t|t
  · exact Or.inl (directions h.unit (tilted_price h) t r)
  have q := directions k.unit (flat_price (b:=b) h) t.neg r.rev
  right
  rcases q with z|z|z|z
  · exact Or.inr (Or.inr (Or.inl (by linarith only [z])))
  · exact Or.inr (Or.inr (Or.inr (by linarith only [z])))
  · exact Or.inl (by linarith only [z])
  · exact Or.inr (Or.inl (by linarith only [z]))

private theorem inner {x y : ℝ} (k : Flat b) (hx : |x| ≤ 1.07) (hy : |y| ≤ 1.07) :
    |b.c*x+b.s*y| < 1.18 := by
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_pos k.unit.c_pos]
  linarith only [mul_le_mul k.unit.c_le hx (abs_nonneg _) zero_le_one,
    mul_le_mul k.small hy (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.05)]

theorem short (h : Slant a) (k : Flat b) (g : Sep a b)
    (x : |b.x-a.x| ≤ 1.07) (y : |b.y-a.y| ≤ 1.07) :
    four a (b.x-a.x) (b.y-a.y) (price a b) := by
  rcases four_or h k g with z|z
  · exact z
  have p := price_lo h k
  have r := abs_lt.mp (inner k x y)
  have s := abs_lt.mp (inner k y (show |-(b.x-a.x)| ≤ 1.07 by rwa [abs_neg]))
  rcases z with z|z|z|z <;> exfalso <;> linarith only [p,r.1,r.2,s.1,s.2,z]

/-- The two exceptional neighbours share the same right wall.
    Their positive horizontal normal is the only remaining flat normal. -/
theorem long {L : ℝ} (h : Slant a) (k : Flat b) (g : Sep a b)
    (lo : 0.80*a.c ≤ a.s) (hi : a.s ≤ 0.87*a.c)
    (l : L ≤ 3.8770836) (wall : b.x+b.h ≤ L) (xl : 2.182 ≤ a.x)
    (x0 : 0 ≤ b.x-a.x) (y0 : -0.61 ≤ b.y-a.y) (y1 : b.y-a.y ≤ 0.49) :
    four a (b.x-a.x) (b.y-a.y) (price a b) := by
  rcases four_or h k g with z|z
  · exact z
  obtain ⟨i,q,Q⟩ := refine_i h lo hi
  have x : b.x-a.x+b.h ≤ 1.696 := by linarith only [wall,l,xl]
  have y : |b.y-a.y+(a.c-a.s)/2| ≤ 0.57 :=
    abs_le.mpr ⟨by linarith only [q,y0],by linarith only [Q,y1]⟩
  have f : |b.x-a.x| ≤ 1.2 := abs_le.mpr
    ⟨by linarith only [x0],by linarith only [x,k.unit.h_lo]⟩
  have e : |b.y-a.y| ≤ 0.61 := abs_le.mpr ⟨y0,by linarith only [y1]⟩
  have p := price_lo h k
  have r := mul_le_mul k.small f (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.05)
  have t := mul_le_mul k.unit.c_le e (abs_nonneg _) zero_le_one
  have o := mul_le_mul k.small e (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.05)
  rw [← abs_mul] at r o
  rw [← abs_of_pos k.unit.c_pos,← abs_mul] at t
  rcases z with z|z|z|z
  · have y' := mul_le_mul_of_nonneg_left y (abs_nonneg b.s)
    rw [← abs_mul] at y'
    unfold price at z
    linarith only [z,x,(abs_le.mp y').2,k.rise,k.small,
      mul_le_mul_of_nonneg_right k.unit.c_le x0,mul_le_mul k.cl i (by norm_num) k.unit.c_pos.le]
  all_goals linarith only [z,p,(abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp r).1,
    (abs_le.mp r).2,(abs_le.mp o).1,mul_nonneg k.unit.c_pos.le x0]

end Domino.Eleven.Corner
