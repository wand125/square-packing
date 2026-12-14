import MeshBase

/-! The oblique side intervals. A and B lie on successive rows at
horizontal separation p/2. The strip wall rules out missing both. -/
noncomputable section
namespace Stagger
variable {c s r R u v : ℝ}

theorem miss (e : c^2+s^2=1) (pc : 0 ≤ c) (ps : 0 ≤ s)
    (pa : 0 ≤ r) (sa : r < 1/2) (pb : 0 ≤ u) (nh : ¬ Hit c s r (-u)) :
    1/2 ≤ s*r+c*u ∨ 1/2 ≤ s*u-c*r := by
  have a := mul_nonneg ps pa
  have b := mul_nonneg pc pb
  have d : c*r < 1/2 := by linarith [mul_le_mul_of_nonneg_right (abs_le.mp (comp e)).2 pa]
  by_contra! k
  apply nh
  simp only [Hit,abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [mul_nonneg ps pb]

theorem first_lower (p : 0 ≤ c) (k : 0 ≤ s) (z : c^2+s^2=1)
    (r1 : r < 1-h c s) (t : 1/2 ≤ s*r+c*u) : 3/8 ≤ u := by
  rw [h,abs_of_nonneg p,abs_of_nonneg k] at r1
  have cp : 0 < c := by
    by_contra! f
    have e : c=0 := le_antisymm f p
    have one : s=1 := by nlinarith
    rw [e,one] at r1 t
    linarith
  have k1 : 0 ≤ (1-s)^2*(1-c) :=
    mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp (comp z)).2])
  apply le_of_mul_le_mul_left _ cp
  linarith only [t,mul_le_mul_of_nonneg_left r1.le k,k1,
    mul_nonneg cp.le (sq_nonneg (s-1/2))]

theorem shoulder_pos (e : c^2+s^2=1) (pc : 0 ≤ c) (ps : 0 ≤ s)
    (pa : 0 ≤ r) (sa : 0 ≤ R) (sum : r+R<1/2)
    (gap : r < 1-h c s) (pu : 0 ≤ u) (pv : 0 ≤ v) (height : u+v=q)
    (cond : u<1/2 ∨ R≤1/4) : Hit c s r (-u) ∨ Hit c s R (-v) := by
  have a : ∀ {b a : ℝ}, 0 ≤ a → 0 ≤ b → 1/2 ≤ s*b-c*a → 1/2 ≤ b := by
    intro b a ha hb h'
    have sl : s ≤ 1 := (abs_le.mp (comp (show s^2+c^2=1 by linarith))).2
    linarith only [h',mul_nonneg pc ha,mul_le_mul_of_nonneg_right sl hb]
  by_contra! n
  rcases miss e pc ps pa (by linarith) pu n.1 with l|l
  · rcases miss e pc ps sa (by linarith) pv n.2 with t|t
    · rcases eq_or_lt_of_le ps with b|b
      · have cl : c ≤ 1 := (abs_le.mp (comp e)).2
        rw [← b] at l t
        nlinarith only [l,t,congrArg (fun z => c*z) height,
          mul_le_mul_of_nonneg_right cl qpos.le,qhi]
      nlinarith only [l,t,mul_lt_mul_of_pos_left sum b,congrArg (fun z => c*z) height,
        e,qsq,sq_nonneg (s-1/2),sq_nonneg (c-q)]
    linarith only [a sa pv t,first_lower pc ps e gap l,height,qhi]
  · have u1 := a pa pu l
    have R1 : R ≤ 1/4 := cond.resolve_left u1.not_gt
    have v1 : v < 3/8 := by linarith [qhi]
    have k1 : R^2+(-v)^2 < 1/4 := by
      nlinarith [mul_nonneg sa (sub_nonneg.mpr R1),
        mul_nonneg pv (sub_nonneg.mpr v1.le)]
    exact n.2 (ball e k1)

theorem shoulder (e : c^2+s^2=1) (pa : 0 ≤ r) (sa : 0 ≤ R) (sum : r+R<1/2)
    (gap : r < 1-h c s) (pu : 0 ≤ u) (pv : 0 ≤ v) (height : u+v=q)
    (cond : u<1/2 ∨ R≤1/4) : Hit c s r (-u) ∨ Hit c s R (-v) := by
  rcases le_total 0 c with pc|pc <;> rcases le_total 0 s with ps|ps
  · exact shoulder_pos e pc ps pa sa sum gap pu pv height cond
  · have a := shoulder_pos (c := -s) (s:=c) (by nlinarith) (by linarith) pc pa sa sum
      (by simpa only [h,abs_neg,add_comm] using gap) pu pv height cond
    have t : Hit (-c) (-s) r (-u) ∨ Hit (-c) (-s) R (-v) :=
      Or.imp (fun z => turn (by simpa using z)) (fun z => turn (by simpa using z)) a
    exact t.imp reverse reverse
  · have a := shoulder_pos (c:=s) (s:=-c) (by nlinarith) ps (by linarith) pa sa sum
      (by simpa only [h,abs_neg,add_comm] using gap) pu pv height cond
    exact a.imp turn turn
  · have a := shoulder_pos (c:=-c) (s:=-s) (by nlinarith) (by linarith) (by linarith) pa sa sum
      (by simpa only [h,abs_neg] using gap) pu pv height cond
    exact a.imp reverse reverse

end Stagger
