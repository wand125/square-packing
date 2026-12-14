import PotSame

noncomputable section
namespace Domino.Row
open Tn5

namespace Profile
variable {f : ℝ → ℝ} {w p r q : ℝ} (P : Profile f w p r q)
include P

private theorem plateau {m : ℝ} (h : q ≤ δ) :
    1+B m ≤ r/2-δ*p+(f (-m)-δ*m) := by
  have b : r/2-δ ≤ p*(f (-m)-δ*m) := by
    rcases le_or_gt (p*m) 1 with hm|hm
    · have a := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hm)
      linarith only [a,P.right_eq,mul_le_mul_of_nonneg_left (P.left (-m)) P.hp.le]
    have a := mul_nonneg (show 0 ≤ w-δ by linarith [P.range.1,δrange.2]) (sub_nonneg.mpr hm.le)
    linarith only [a,P.left_eq,mul_le_mul_of_nonneg_left (P.other (-m)) P.hp.le]
  apply le_of_mul_le_mul_left _ P.hp
  linarith only [b,high_twin P.hp P.hr P.he,mul_le_mul_of_nonneg_left (Blast m) P.hp.le]

private theorem shoulder {m : ℝ} (hm : 0 ≤ m) (h : δ ≤ q) :
    1+B m ≤ r/2-δ*p+(f (-m)-δ*m) := by
  have hp : p ≤ 1 := by
    have ht := mul_nonneg P.hr.le (show 0 ≤ q by linarith [δrange.1])
    linarith [P.hq]
  have a : (1-2*q)/4 ≤ r/2-δ*p+w-1 := by
    apply le_of_mul_le_mul_left _ P.hr
    linarith only [P.hw,P.hq,P.he,quarter P.hp.le hp P.hr P.he]
  rcases le_or_gt m (1/2) with hj|hj
  · have b := mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ 1-2*q by linarith [P.range.1,P.qrange.1])
    have c := mul_nonneg hm (show 0 ≤ 0.122-δ by linarith [δrange.2])
    linarith only [P.left (-m),a,b,c,Bfirst m,hm]
  have b := mul_nonneg (sub_nonneg.mpr hj.le) (sub_nonneg.mpr h)
  linarith only [P.left (-m),a,b,Blast m,Cpot_range.2,δrange.2]

theorem high_mixed {v m : ℝ} (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hw : 1+δ*m+B m ≤ w+f (-m)) :
    1+B m ≤ f v-δ*v+(f (-m)-δ*m) := by
  rcases le_or_gt (q+δ) 0 with h|h
  · linarith only [hw,P.left v,mul_nonpos_of_nonpos_of_nonneg h hv]
  have k : r/2-δ*p ≤ f v-δ*v := by
    rcases le_or_gt v p with h₁|h₁
    · linarith only [P.left v,P.left_eq,mul_nonneg h.le (sub_nonneg.mpr h₁)]
    have t := mul_nonneg (sub_nonneg.mpr h₁.le) (show 0 ≤ w-δ by linarith [P.range.1,δrange.2])
    linarith only [P.right v,P.right_eq,t]
  rcases le_total q δ with hq|hq
  · linarith only [P.plateau (m:=m) hq,k]
  linarith only [P.shoulder hm hq,k]
end Profile

private theorem width {A : Sq} (ha : A.Unit) (t : ℝ) :
    1/2 ≤ A.w 1 t ∧ t/2 ≤ A.w 1 t ∧ -t/2 ≤ A.w 1 t := by
  let a := A.c*1+A.s*t
  let b := A.c*t-A.s*1
  have e : |a|^2+|b|^2=1^2+t^2 := by rw [sq_abs,sq_abs]; exact ha.frame 1 t
  change 1/2 ≤ (|a|+|b|)/2 ∧ t/2 ≤ (|a|+|b|)/2 ∧ -t/2 ≤ (|a|+|b|)/2
  have k := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  have l := abs_nonneg a
  have m := abs_nonneg b
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg t]

private theorem steep {A : Sq} (ha : A.Unit) {u v : ℝ} (hv : 12/5 < v) :
    1 + Fpot u - Fpot v ≤ A.w 1 v + A.w 1 u + (u-v)*δ := by
  have w₀ := width ha u
  have h : 0.378 ≤ A.w 1 u+δ*u := by
    rcases le_or_gt (-1) u with h|h
    · linarith only [w₀.1,δrange.2,mul_nonneg (show 0 ≤ δ by linarith [δrange.1]) (sub_nonneg.mpr h)]
    linarith only [w₀.2.2,δrange.2,
      mul_nonneg (show 0 ≤ 1/2-δ by linarith [δrange.2]) (sub_nonneg.mpr h.le)]
  have wk : 6/13*v+5/26 ≤ A.w 1 v := by
    have sq : 1+v^2 ≤ 4*(A.w 1 v)^2 := by
      have e : |A.c*1+A.s*v|^2+|A.c*v-A.s*1|^2=1+v^2 := by
        rw [sq_abs,sq_abs,ha.frame 1 v,one_pow]
      unfold Sq.w
      linarith only [e,mul_nonneg (abs_nonneg (A.c*1+A.s*v)) (abs_nonneg (A.c*v-A.s*1))]
    have ss : (6/13*v+5/26)^2 ≤ (A.w 1 v)^2 := by
      linarith only [sq,sq_nonneg (5*v-12)]
    nlinarith only [ss,A.w_nonneg 1 v,hv]
  have t := mul_nonneg (sub_nonneg.mpr hv.le) (show 0 ≤ 6/13-δ by linarith [δrange.2])
  linarith only [h,t,wk,(Fbound u).2,(Fbound v).1,Cpot_range.2,δrange.2]

theorem high_row {A : Sq} (ha : A.Unit) (hn : A.s ≠ 0) {u v : ℝ} (h : u ≤ v) :
    1 + Fpot u - Fpot v ≤ A.w 1 v + A.w 1 u + (u-v)*δ := by
  rcases lt_or_ge (12/5) v with hv|hv
  · exact steep ha hv
  obtain ⟨⟨p,r,q,P⟩,⟨a,b,c,R⟩⟩ := profiles ha hn
  rcases le_or_gt 0 u with hu|hu
  · rw [Fp hu (h.trans hv),Fp (hu.trans h) hv]
    linarith only [P.same hu h,Bnonneg (sub_nonneg.mpr h)]
  have e := Fn (m:=-u) (by linarith)
  rw [neg_neg] at e
  rw [e]
  rcases le_or_gt v 0 with hs|hs
  · have k := Fn (m:=-v) (by linarith)
    rw [neg_neg] at k
    rw [k]
    have f := R.same (s:=-v) (t:=-u) (by linarith) (by linarith)
    have j := Bsub (show 0 ≤ -v by linarith) (show 0 ≤ -u-(-v) by linarith)
    rw [show -v+(-u-(-v)) = -u by ring] at j
    simp only [neg_neg] at f
    linarith only [j,f]
  rw [Fp hs.le hv]
  have hw := R.same (s:=0) (t:=-u) le_rfl (by linarith)
  simp only [neg_zero,neg_neg,sub_zero,ha.w1] at hw
  have b' := P.high_mixed hs.le (m:=-u) (by linarith) (by rw [neg_neg]; exact hw)
  rw [neg_neg] at b'
  linarith only [b']

end Domino.Row
