import DomGenSection
import DomAllocation

/-! When two central squares almost saturate both sections, the midpoint
of either exceptional chord lies within 0.08 of the center abscissa. -/
noncomputable section
namespace Domino
open Tn5 Set
variable {A : Sq} {b Y c p w t d : ℝ}

private theorem make_center (hc : 0<c) (hs : p≤c) (up : c<0.808) (slope : 0.73*c<p)
    (nr : c^2+p^2=1) (frac : 2*c*p*w=c+p-2*|d|)
    (a : c*w≤1) (g : 0.28<w) (h : w<1.06)
    (l : 1.39<c+p) (r : c+p<1.415) :
    ∃ t : ℝ, |t| < 0.08 ∧ 2*|c*t+p*d| ≤ 1-c*w ∧ 2*|c*d-p*t| ≤ 1-p*w := by
  obtain ⟨k,hk,dk⟩ : ∃ k : ℝ, |k|=1 ∧ d=k*(c+p-2*c*p*w)/2 := by
    rcases le_total 0 d with z|z
    · rw [abs_of_nonneg z] at frac
      exact ⟨1,abs_one,by linarith⟩
    rw [abs_of_nonpos z] at frac
    exact ⟨-1,by norm_num,by linarith⟩
  let t := k*(c*(1-c*w)-p*(1-p*w))/2
  have proj1 : c*t+p*d=k*(1-c*w)/2 := by
    unfold t
    rw [dk]
    linear_combination (k*(1-c*w)/2)*nr
  have proj2 : c*d-p*t=k*(1-p*w)/2 := by
    unfold t
    rw [dk]
    linear_combination (k*(1-p*w)/2)*nr
  have single (u : ℝ) (v : u*w ≤ 1) : 2*|k*(1-u*w)/2| ≤ 1-u*w := by
    rw [abs_div,abs_mul,hk,one_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
      abs_of_nonneg (sub_nonneg.mpr v)]
    linarith
  have mid : |t| < 0.08 := by
    have j : |1-(c+p)*w| < 0.65 := by
      rw [abs_lt]
      have pos : 0<w := by linarith
      constructor
      · linarith only [mul_le_mul r.le h.le pos.le (by norm_num)]
      linarith only [mul_le_mul l.le g.le (by norm_num) (by linarith)]
    unfold t
    rw [show c*(1-c*w)-p*(1-p*w)=(c-p)*(1-(c+p)*w) by ring,abs_div,abs_mul,hk,
      one_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs),abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have delta : c-p≤0.22 := by linarith
    linarith only [mul_le_mul delta j.le (abs_nonneg _) (by norm_num)]
  refine ⟨t,mid,?_,?_⟩
  · rw [proj1];exact single c a
  rw [proj2]
  exact single p ((mul_le_mul_of_nonneg_right hs (by linarith : 0≤w)).trans a)

private theorem tilted_mid (u : A.Unit) (sl : 0.73*A.c< |A.s|) (up : A.c<0.808)
    (lo : 1.39<A.c+|A.s|) (hi : A.c+|A.s| < 1.415) (g : 0.28<w) (h : w<1.06)
    (e : 2*A.c*|A.s| *w=A.c+|A.s| -2*|Y-A.y|) :
    ∃ t : ℝ, |t| < 0.08 ∧ 2*|A.c*t+A.s*(Y-A.y)| ≤ 1-A.c*w ∧
      2*|A.c*(Y-A.y)-A.s*t| ≤ 1-|A.s| *w := by
  have a : A.c*w ≤ 1 := by linarith only [mul_le_mul up.le h.le (by linarith) (by norm_num)]
  obtain ⟨t,m,b,q⟩ := make_center u.c_pos u.2 up sl
    (by rw [sq_abs,u.1]) e a g h lo hi
  rcases le_total 0 A.s with f|f
  · rw [abs_of_nonneg f] at b q ⊢
    exact ⟨t,m,b,q⟩
  rw [abs_of_nonpos f] at b q ⊢
  refine ⟨-t,by rwa [abs_neg],?_,?_⟩
  · rw [show A.c*(-t)+A.s*(Y-A.y) = -(A.c*t+ -A.s*(Y-A.y)) by ring,abs_neg]
    exact b
  rw [show A.s*(-t)= -A.s*t by ring]
  exact q

theorem steep_middle (u : A.Unit) (sl : 0.73*A.c< |A.s|) (up : A.c<0.808)
    (q : 0.952<2*A.c*|A.s|) (l : 0.207< |Y-A.y|) (h : |Y-A.y| < 0.551)
    (wn : 0 ≤ w) (e : 2*A.c*|A.s| *w=A.c+|A.s| -2*|Y-A.y|) :
    0.28<w ∧ w<1.06 ∧
    ∃ t : ℝ, |t-A.x| < 0.08 ∧ ∀ x ∈ Ioo (t-w/2) (t+w/2), A.Inn x Y := by
  have ps := phase_sq u
  have low : 1.39<A.c+|A.s| := by nlinarith only [q,ps,abs_nonneg A.s,u.c_pos]
  have high : A.c+|A.s| < 1.415 := by
    have r := u.h_hi
    unfold Sq.h k at r
    linarith [rtRange.2]
  have prod : 2*A.c*|A.s| ≤ 1 := by nlinarith only [u.1,sq_abs A.s,sq_nonneg (A.c- |A.s|)]
  have a : 0.28<w := by linarith only [mul_le_mul_of_nonneg_right prod wn,e,low,h]
  have b : w<1.06 := by linarith only [mul_le_mul_of_nonneg_right q.le wn,e,high,l]
  have z : A.s≠0 := by intro r;rw [r,abs_zero] at sl;linarith [u.c_pos]
  obtain ⟨t,m,p1,p2⟩ := tilted_mid u sl up low high a b e
  refine ⟨a,b,A.x+t,by simpa only [add_sub_cancel_left] using m,?_⟩
  intro x hx
  have i : |x-A.x-t| < w/2 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  constructor
  · rw [show A.c*(x-A.x)+A.s*(Y-A.y)=A.c*t+A.s*(Y-A.y)+A.c*(x-A.x-t) by ring]
    exact axis_strict (by rwa [abs_of_nonneg u.c_nonneg]) u.c_pos.ne' i
  rw [show A.c*(Y-A.y)-A.s*(x-A.x)=A.c*(Y-A.y)-A.s*t+(-A.s)*(x-A.x-t) by ring]
  exact axis_strict (by rwa [abs_neg]) (neg_ne_zero.mpr z) i
end Domino
