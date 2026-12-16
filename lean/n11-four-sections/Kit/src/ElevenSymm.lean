import ElevenMarks

noncomputable section
namespace Domino.Eleven.Mark
open Tn5
variable {a : Sq}

/-- The half-angle certificate after clearing 200 (1+c)^2. -/
theorem barrier {c s : ℝ} (lo : 0 ≤ c) (hi : 0 ≤ s) (h : c^2+s^2=1) :
    low*c^2+0.94*c*s+0.810*s^2 < c+s := by
  have d : 0 ≤ 6*(1+c)-4*s := by linarith only [lo,h,sq_nonneg c,sq_nonneg (1-s)]
  have e : 0 ≤ c+s-1-0.94*c*s+0.18*s^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 200*(1+c)^2 by positivity)
    rw [mul_zero]
    calc
      0 ≤ s*(6*(1+c)-4*s)*(5*s-(1+c))^2 + 4*(1+c)*s^3 := by positivity
      _ = _ := by linear_combination -(200*(1+c)-194*(1+c)*s+100*s^2)*h
  unfold low
  linarith only [e,h,sq_nonneg s]

theorem cs_dot {c s x y : ℝ} (circle : c^2+s^2=1)
    (d : x^2+y^2<1) : c*x+s*y<1 := by
  have k : (c*x+s*y)^2+(s*x-c*y)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*circle
  nlinarith only [k,d,sq_nonneg (s*x-c*y)]

theorem avoid (p q : ℝ) (n : ¬(|p|<1/2 ∧ |q|<1/2)) (u : p<1/2) (l : -(1/2)<q) :
    p ≤ -(1/2) ∨ 1/2 ≤ q := by
  by_contra! e
  exact n ⟨abs_lt.mpr ⟨e.1,u⟩,abs_lt.mpr ⟨l,e.2⟩⟩

/-- In the bottom strip the corner and side marks cannot both miss.
    Their short mutual distance eliminates opposite faces in one frame. -/
private theorem sidewall {c s x y : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (circle : c^2+s^2=1)
    (wall : (c+s)/2 ≤ y) (minY : 1/2 ≤ y) (maxY : y ≤ low)
    (minX : low ≤ x) (maxX : x ≤ diag)
    (noC : ¬(|c*(low-x)+s*(low-y)| < 1/2 ∧ |c*(low-y)-s*(low-x)| < 1/2))
    (noW : ¬(|c*(diag-x)+s*(0.810-y)| < 1/2 ∧ |c*(0.810-y)-s*(diag-x)| < 1/2)) :
    False := by
  have cl : c ≤ 1 := by linarith only [circle,sq_nonneg s,sq_nonneg (1-c)]
  have sl : s ≤ 1 := by linarith only [circle,sq_nonneg c,sq_nonneg (1-s)]
  have p := mul_nonneg hc (sub_nonneg.mpr minX)
  have q := mul_nonneg hs (sub_nonneg.mpr maxY)
  have u := mul_nonneg hc (sub_nonneg.mpr maxX)
  have v := mul_nonneg hs (sub_nonneg.mpr maxX)
  have j := mul_nonneg hc (sub_nonneg.mpr maxY)
  have k := mul_nonneg hs (sub_nonneg.mpr minX)
  have bnd := barrier hc hs circle
  have cw := cs_dot circle (show (diag-low)^2+(0.810-low)^2 < 1 by norm_num [diag,low])
  have wc := cs_dot circle (show (low-0.810)^2+(diag-low)^2 < 1 by norm_num [diag,low])
  rw [and_comm] at noW
  unfold low diag at *
  have r := mul_le_mul_of_nonneg_right sl (sub_nonneg.mpr maxY)
  have t := mul_le_mul_of_nonneg_right cl (sub_nonneg.mpr minX)
  rcases avoid _ _ noC (by linarith only [p,r,minY]) (by linarith only [k,j]) with a|a <;>
    rcases avoid _ _ noW (by linarith only [v,cl,mul_nonneg hc (sub_nonneg.mpr minY)])
      (by linarith only [u,q,sl]) with b|b
  · have gap : diag-x ≤ 0.44 := by unfold diag; linarith only [a,t,q]
    have dist := cs_dot circle (show 0.378^2+0.88^2 < 1 by norm_num)
    unfold diag at gap
    linarith only [b,j,dist,mul_le_mul_of_nonneg_left gap hs]
  · linarith only [a,b,cw]
  · linarith only [a,b,wc]
  linarith only [wall,bnd,congrArg (fun t : ℝ => t*y) circle,mul_nonneg hc hs,
    mul_le_mul_of_nonneg_left a hc,mul_le_mul_of_nonneg_left b hs]

theorem swapped (a : Sq) (p : Pt)
    (u : |(-a.s)*(p.1-a.x)+a.c*(p.2-a.y)| < 1/2)
    (v : |(-a.s)*(p.2-a.y)-a.c*(p.1-a.x)| < 1/2) : hit a p := by
  unfold hit Sq.Inn
  rw [show (-a.s)*(p.2-a.y)-a.c*(p.1-a.x)= -(a.c*(p.1-a.x)+a.s*(p.2-a.y)) by ring,
    abs_neg] at v
  rw [show (-a.s)*(p.1-a.x)+a.c*(p.2-a.y)= a.c*(p.2-a.y)-a.s*(p.1-a.x) by ring] at u
  exact ⟨v,u⟩

theorem frame (h : a.Unit) : ∃ c s : ℝ, 0≤c ∧ 0≤s ∧ c^2+s^2=1 ∧ (c+s)/2=a.h ∧
    ∀ p : Pt, |c*(p.1-a.x)+s*(p.2-a.y)| < 1/2 →
      |c*(p.2-a.y)-s*(p.1-a.x)| < 1/2 → hit a p := by
  rcases le_total 0 a.s with l|l
  · exact ⟨a.c,a.s,h.c_pos.le,l,h.1,by simp [Sq.h,abs_of_nonneg l],fun _ i j => ⟨i,j⟩⟩
  exact ⟨-a.s,a.c,neg_nonneg.mpr l,h.c_pos.le,by linarith only [h.1],
    by simp [Sq.h,abs_of_nonpos l,add_comm],swapped a⟩

theorem bottom (h : a.Unit) (xl : a.h ≤ a.x) (yl : a.h ≤ a.y)
    (x : a.x ≤ diag) (y : a.y ≤ low)
    (u : ¬hit a C) (v : ¬hit a (diag,0.810)) : False := by
  rcases le_total a.x low with k|k
  · have g {t : ℝ} (l : a.h ≤ t) (r : t ≤ low) : |low-t| ≤ low-a.h := by
      rw [abs_of_nonneg (sub_nonneg.mpr r)]
      exact sub_le_sub_left l _
    have e := (exterior h (x:=low) (y:=low) u (g xl k) (g yl y)).1
    unfold low at e
    linarith only [e]
  obtain ⟨c,s,b,d,i,j,f⟩ := frame h
  exact sidewall b d i (j.trans_le yl) (h.h_lo.trans yl) y k x
    (fun r => u (f C r.1 r.2)) (fun r => v (f (diag,0.810) r.1 r.2))

def spin (a : Sq) : Sq := ⟨cap-a.y,a.x,a.c,a.s⟩

structure InBox (a : Sq) : Prop where
  unit : a.Unit
  xl : a.h ≤ a.x
  xh : a.x+a.h ≤ cap
  yl : a.h ≤ a.y
  yh : a.y+a.h ≤ cap

theorem InBox.rotate (h : InBox a) : InBox (spin a) := by
  refine ⟨h.unit,?_,?_,h.xl,h.xh⟩
  · change a.h ≤ cap-a.y
    linarith only [h.yh]
  change cap-a.y+a.h ≤ cap
  linarith only [h.yl]

def ro (z : Label) : Label := (z.1,z.2+1)
def tr (z : Label) : Label := (z.1,if z.1=1 then 3-z.2 else -z.2)
def sw (a : Sq) : Sq := ⟨a.y,a.x,a.c,-a.s⟩
theorem ro_bij : Function.Bijective ro := by
  have e : Function.LeftInverse (fun z : Label => (z.1,z.2-1)) ro := by intro z; revert z; decide
  have f : Function.RightInverse (fun z : Label => (z.1,z.2-1)) ro := by intro z; revert z; decide
  exact ⟨e.injective,f.surjective⟩

theorem tr_bij : Function.Bijective tr := by
  have e : Function.Involutive tr := by intro z; revert z; decide
  exact e.bijective

def orbit (j : Fin 4) (a : Sq) := 
  if j=0 then a else if j=1 then spin a else if j=2 then spin (spin a) else spin (spin (spin a))

def orientBy (k : Fin 4) (b : Bool) (a : Sq) := if b then sw (orbit k a) else orbit k a

end Domino.Eleven.Mark
