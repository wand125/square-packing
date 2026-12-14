import PotDefs

noncomputable section
namespace Domino.Row
open Tn5

/-- One positive and one negative break point for a non-horizontal square. -/
structure Profile (f : ℝ → ℝ) (w p r q : ℝ) : Prop where
  hp : 0 < p
  hr : 0 < r
  he : r^2 = 1+p^2
  hw : 2*r*w = 1+p
  hq : 2*r*q = 1-p
  left : ∀ t : ℝ, w-q*t ≤ f t
  right : ∀ t : ℝ, q+w*t ≤ f t
  other : ∀ t : ℝ, -q-w*t ≤ f t

private theorem makeProfile (f : ℝ → ℝ) {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a^2+b^2=1) (hw : 2*w=a+b)
    (hf : ∀ t : ℝ, f t = (|a+b*t|+|a*t-b|)/2) :
    ∃ p r q, Profile f w p r q := by
  refine ⟨b/a,1/a,(a-b)/2,div_pos hb ha,one_div_pos.mpr ha,?_,?_,?_,?_,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
  · intro t
    rw [hf]
    linarith only [hw,le_abs_self (a+b*t),neg_le_abs (a*t-b)]
  · intro t
    rw [hf]
    linarith only [congrArg (fun x : ℝ => x*t) hw,le_abs_self (a+b*t),le_abs_self (a*t-b)]
  · intro t
    rw [hf]
    linarith only [congrArg (fun x : ℝ => x*t) hw,neg_le_abs (a+b*t),neg_le_abs (a*t-b)]

theorem profiles {A : Sq} (ha : A.Unit) (hn : A.s ≠ 0) :
    (∃ p r q, Profile (A.w 1) A.h p r q) ∧
    (∃ p r q, Profile (fun t => A.w 1 (-t)) A.h p r q) := by
  have hc := lt_of_lt_of_le (abs_pos.mpr hn) ha.2
  have he := ha.1
  rcases lt_or_gt_of_ne hn with hs|hs
  · constructor
    · apply makeProfile _ (a := -A.s) (b := A.c) (by linarith) hc (by nlinarith)
      · unfold Sq.h
        rw [abs_of_neg hs]
        ring
      intro t
      unfold Sq.w
      rw [show -A.s*t-A.c = -(A.c*1+A.s*t) by ring,abs_neg,
          show -A.s+A.c*t = A.c*t-A.s*1 by ring,add_comm (|A.c*1+A.s*t|)]
    · apply makeProfile _ (a := A.c) (b := -A.s) hc (by linarith) (by nlinarith)
      · unfold Sq.h
        rw [abs_of_neg hs]
        ring
      intro t
      unfold Sq.w
      rw [show A.c*1+A.s*(-t) = A.c+(-A.s)*t by ring,
        show A.c*(-t)-A.s*1 = -(A.c*t-(-A.s)) by ring,abs_neg]
  constructor
  · apply makeProfile _ (a := A.c) (b := A.s) hc hs he
    · unfold Sq.h
      rw [abs_of_pos hs]
      ring
    intro t
    simp [Sq.w]
  · apply makeProfile _ (a := A.s) (b := A.c) hs hc (by linarith)
    · unfold Sq.h
      rw [abs_of_pos hs]
      ring
    intro t
    unfold Sq.w
    rw [show A.c*1+A.s*(-t) = -(A.s*t-A.c) by ring,
        show A.c*(-t)-A.s*1 = -(A.s+A.c*t) by ring,abs_neg,abs_neg,add_comm (|A.s*t-A.c|)]

namespace Profile
variable {f : ℝ → ℝ} {w p r q : ℝ} (P : Profile f w p r q)
include P
theorem range : 1/2 ≤ w ∧ w ≤ 0.71 := by
  have hr := P.hr
  have hp := P.hp
  have e := P.he
  have lo : r ≤ 1+p := by nlinarith
  have hi : 1+p ≤ 1.42*r := by nlinarith [sq_nonneg (p-1)]
  constructor
  · apply le_of_mul_le_mul_left _ hr
    linarith [P.hw]
  · apply le_of_mul_le_mul_left _ hr
    linarith [P.hw]

theorem qrange : w + q ≤ 1 ∧ w - q ≤ 1 := by
  have hr := P.hr
  have hp := P.hp
  have e := P.he
  have lo : 1 ≤ r := by nlinarith
  have hi : p ≤ r := by nlinarith
  constructor <;> apply le_of_mul_le_mul_left _ hr <;> linarith [P.hw,P.hq]

theorem left_eq : w-q*p = r/2 := by
  apply mul_left_cancel₀ P.hr.ne'
  linarith only [P.hw,P.he,congrArg (fun x : ℝ => x*p) P.hq]

theorem right_eq : q+w*p = r/2 := by
  apply mul_left_cancel₀ P.hr.ne'
  linarith only [P.hq,P.he,congrArg (fun x : ℝ => x*p) P.hw]

theorem neg_eq : p*w+q = r/2 := by linarith only [P.right_eq]
theorem neg_eq' : -q*p+w = r/2 := by linarith only [P.left_eq]

theorem pos_second (t : ℝ) (ht : 0 ≤ t) : w ≤ f t+t*(1-w) := by
  linarith only [P.left t,mul_nonneg ht (sub_nonneg.mpr P.qrange.1)]

theorem neg_second (t : ℝ) (ht : 0 ≤ t) : w ≤ f (-t)+t*(1-w) := by
  linarith only [P.left (-t),mul_nonneg ht (sub_nonneg.mpr P.qrange.2)]

theorem floor_one : 1-w ≤ r/2-p*(1-w) := by
  apply le_of_mul_le_mul_left _ P.hr
  linarith only [P.hw,congrArg (fun x : ℝ => x*p) P.hw,sq_nonneg (1+p-r)]

theorem pos_first (t : ℝ) (_ht : 0 ≤ t) : 1-w ≤ f t-t*(1-w) := by
  rcases le_or_gt t p with h|h
  · linarith only [P.left t,P.left_eq,P.floor_one,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr P.qrange.2)]
  linarith only [P.right t,P.right_eq,P.floor_one,
    mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 2*w-1 by linarith [P.range.1])]

end Profile
end Domino.Row
