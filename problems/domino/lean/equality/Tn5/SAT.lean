import Tn5.SATFlat
noncomputable section
namespace Tn5.SAT

variable {A B : Sq} {u v t s z a b : ℝ}
def top (A : Sq) (u v z : ℝ) :=
  max (z*g A u v / f A u v) (-z*f A u v / g A u v)
def both (A B : Sq) (u v z : ℝ) := max (top A u v z) (top B u v z)

private theorem linf (A : Sq) (u v t z : ℝ) :
    f A (t*u-z*v) (t*v+z*u)= t*f A u v-z*g A u v := by unfold f g;ring
private theorem ling (A : Sq) (u v t z : ℝ) :
    g A (t*u-z*v) (t*v+z*u)= t*g A u v- -z*f A u v := by unfold f g;ring

theorem knot (h : ¬Flat A u v) :
    Flat A (top A u v z*u-z*v) (top A u v z*v+z*u) := by
  unfold Flat at h ⊢
  push Not at h
  rw [linf,ling]
  unfold top
  rcases max_choice (z*g A u v / f A u v) (-z*f A u v / g A u v) with hk|hk
  · left;rw [hk,div_mul_cancel₀ _ h.1,sub_self]
  · right;rw [hk,div_mul_cancel₀ _ h.2,sub_self]

theorem either (h : ¬Flat A u v) (h' : ¬Flat B u v) (e : t=both A B u v z) :
    Flat A (t*u-z*v) (t*v+z*u) ∨ Flat B (t*u-z*v) (t*v+z*u) := by
  unfold both at e
  rcases max_choice (top A u v z) (top B u v z) with hk|hk
  · rw [e,hk];exact .inl (knot h)
  · rw [e,hk];exact .inr (knot h')

private theorem line (ha : a ≠ 0) (ht : b/a ≤ t) :
    |t*a-b|=|a| * (t-b/a) := by
  rw [show t*a-b=a*(t-b/a) by rw [mul_sub,mul_div_cancel₀ _ ha];ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]

private theorem balance (ha : a ≠ 0) (ht : b/a ≤ t) (hs : -b/a ≤ s) :
    |t*a-b|+|s*a- -b|=(t+s) * |a| := by
  rw [line ha ht,line ha hs,neg_div]
  ring

theorem add_w (h : ¬Flat A u v) (ht : top A u v 1 ≤ t) (hs : top A u v (-1) ≤ s) :
    A.w (t*u-1*v) (t*v+1*u) + A.w (s*u- -1*v) (s*v+ -1*u)=(t+s)*A.w u v := by
  unfold Flat at h
  push Not at h
  obtain ⟨ft,gt⟩ := max_le_iff.mp ht
  obtain ⟨fs,gs⟩ := max_le_iff.mp hs
  change (|f A _ _|+|g A _ _|)/2+(|f A _ _|+|g A _ _|)/2=_
  rw [linf,ling,linf,ling]
  have a := balance h.1 ft (by simpa only [neg_mul] using fs)
  have b := balance h.2 gt (by simpa only [neg_mul,neg_neg] using gs)
  simp only [neg_mul,neg_neg] at a b ⊢
  change _ = (t+s)*((|f A u v|+|g A u v|)/2)
  linarith only [a,b]

theorem along (ha : A.Unit) (hb : B.Unit) (hn : 0 < u^2+v^2)
    (he : Along A B u v) : Sep A B := by
  by_cases hg : Flat A u v ∨ Flat B u v
  · exact flatEither ha hb hn he hg
  push Not at hg
  let t := both A B u v 1
  let s := both A B u v (-1)
  have ht : top A u v 1 ≤ t ∧ top B u v 1 ≤ t := max_le_iff.mp le_rfl
  have hs : top A u v (-1) ≤ s ∧ top B u v (-1) ≤ s := max_le_iff.mp le_rfl
  have hx : 0 ≤ t+s := by
    have e1 := (max_le_iff.mp ht.1).1
    have e2 := (max_le_iff.mp hs.1).1
    rw [neg_mul,neg_div] at e2
    linarith
  have hj := add_w hg.1 ht.1 hs.1
  have hk := add_w hg.2 ht.2 hs.2
  have nh (a : ℝ) (b : ℝ) (h : b^2=1) : 0 < (a*u-b*v)^2+(a*v+b*u)^2 := by
    have e : (a*u-b*v)^2+(a*v+b*u)^2=(a^2+1)*(u^2+v^2) := by
      linear_combination (u^2+v^2)*h
    rw [e]
    exact mul_pos (by positivity) hn
  by_cases ha1 : Along A B (t*u-1*v) (t*v+1*u)
  · exact flatEither ha hb (nh t 1 (by norm_num)) ha1 (either hg.1 hg.2 rfl)
  by_cases ha2 : Along A B (s*u- -1*v) (s*v+ -1*u)
  · exact flatEither ha hb (nh s (-1) (by norm_num)) ha2 (either hg.1 hg.2 rfl)
  unfold Along at he ha1 ha2
  have hh := mul_le_mul_of_nonneg_left he hx
  linarith only [hh,hj,hk,lt_of_not_ge ha1,lt_of_not_ge ha2]

end Tn5.SAT
