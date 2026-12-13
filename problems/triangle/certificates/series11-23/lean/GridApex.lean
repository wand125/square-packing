import GridBase

/-! Projection bound at the first mesh point next to a vertex. -/
noncomputable section
namespace EquiGrid
variable {A B C D : ℝ}

theorem offset_abs (u : Dir A B) (e : B^2+D^2=1) :
    |A-B/2| = q*|D| := by
  have h : (A-B/2)^2 = q^2*D^2 := by
    unfold Dir at u
    linear_combination u - (3/4)*e + (1-D^2)*qq
  have hh : |A-B/2|^2 = (q*|D|)^2 := by rw [sq_abs,mul_pow,sq_abs,h]
  nlinarith only [hh, abs_nonneg (A-B/2), mul_nonneg qpos.le (abs_nonneg D)]

theorem base_angle (u : Dir A B) :
    q+A*B-d*(A+B) = (A+B-3/2)*(A+B-2*q+1/2)/3 := by
  unfold d
  unfold Dir at u
  linear_combination -u/3 - qq/3

/-- The additional half-width available past the 60 degree endpoint. -/
theorem low_angle (u : Dir A B) (e : B^2+D^2=1)
    (a : 0 ≤ A) (b : 0 ≤ B) (m : 2*A ≤ B) :
    0 ≤ q+A*B-d*(A+B)+A*|D| := by
  rw [base_angle u]
  have bd : B ≤ 1 := le_trans (le_abs_self _) (comp e)
  have de := offset_abs u e
  rw [abs_of_nonpos (by linarith : A-B/2 ≤ 0)] at de
  have df : |D| ≤ 1 := comp (by linarith : D^2+B^2=1)
  have dp := abs_nonneg D
  have f : |D| ≤ 1/2 := by
    have j : q*|D| ≤ B/2 := by linarith
    have k : (q*|D|)^2 ≤ (B/2)^2 := by
      nlinarith only [j,mul_nonneg qpos.le dp,b]
    rw [mul_pow,qq,sq_abs] at k
    nlinarith only [e,k,sq_abs D]
  have g : 1-B ≤ |D|/2 := by
    have h : |D|^2 ≤ |D|/2 := by nlinarith only [dp,f]
    nlinarith only [h,e,sq_abs D, mul_nonneg b (show 0 ≤ 1-B by linarith)]
  have j : 3/2-(A+B) ≤ 2*|D| := by
    nlinarith only [g,de, mul_nonneg dp (show 0 ≤ 1-q by linarith [qhi]),dp]
  have l : A+B ≤ 3/2 := by linarith
  by_cases lo : A+B ≤ 2*q-1/2
  · have p := mul_nonneg_of_nonpos_of_nonpos (by linarith : A+B-3/2 ≤ 0)
      (by linarith : A+B-2*q+1/2 ≤ 0)
    linarith only [p,mul_nonneg a dp]
  · have k : 2*(A+B-2*q+1/2) ≤ 3*A := by linarith [qlo]
    linarith only [mul_le_mul_of_nonneg_right j
      (show 0 ≤ A+B-2*q+1/2 by linarith),mul_le_mul_of_nonneg_right k dp]

/-- When the direction is between the two adjacent mesh edges,
the correction above is unnecessary. -/
theorem middle_angle (u : Dir A B) (a : 0 ≤ A) (b : 0 ≤ B)
    (ab : B ≤ 2*A) (ba : A ≤ 2*B) :
    0 ≤ q+A*B-d*(A+B) := by
  rw [base_angle u]
  have s : 3/2 ≤ A+B := by
    unfold Dir at u
    nlinarith only [a,b,u,qq,mul_nonneg (show 0 ≤ 2*A-B by linarith)
      (show 0 ≤ 2*B-A by linarith)]
  have r : 0 ≤ A+B-2*q+1/2 := by linarith [qhi]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr s) r) (by norm_num)

theorem apex_budget (u : Dir A B) (l : A^2+C^2=1) (r : B^2+D^2=1)
    (a : 0 ≤ A) (b : 0 ≤ B) :
    d*(A+B) ≤ q/2+A*half B D+B*half A C := by
  have v : Dir B A := by unfold Dir at *; linarith
  have g := offset_abs u r
  have h := offset_abs v l
  have u1 : A-B/2 ≤ q*|D| := g ▸ le_abs_self _
  have v1 : B-A/2 ≤ q*|C| := h ▸ le_abs_self _
  have w : A*(A-B/2)+B*(B-A/2)=q^2 := by unfold Dir at u; linarith
  unfold half
  rw [abs_of_nonneg a,abs_of_nonneg b]
  apply le_of_mul_le_mul_left _ qpos
  rcases le_total (2*A) B with y|y
  · rw [abs_of_nonpos (show A-B/2 ≤ 0 by linarith)] at g
    linarith only [mul_nonneg qpos.le (low_angle u r a b y), w,
      mul_le_mul_of_nonneg_left v1 b, congrArg (A*·) g]
  rcases le_total (2*B) A with z|z
  · rw [abs_of_nonpos (show B-A/2 ≤ 0 by linarith)] at h
    linarith only [mul_nonneg qpos.le (low_angle v l b a z), w,
      mul_le_mul_of_nonneg_left u1 a, congrArg (B*·) h]
  linarith only [mul_nonneg qpos.le (middle_angle u a b y z), w,
    mul_le_mul_of_nonneg_left v1 b, mul_le_mul_of_nonneg_left u1 a]

end EquiGrid
