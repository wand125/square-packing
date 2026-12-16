import ElevenAngle

noncomputable section
namespace Domino.Eleven.Data
open Tn5
variable {a b : Sq} {x y : ℝ}

variable (d : Data)
theorem to_interior {A B : ℝ} (h : Angle a) (w : |A| < 1/2) (r : |B| ≤ 0.44) :
    |d.rad a*B| + |d.tau a*A| < 1/2 := by
  rw [abs_mul,abs_mul,abs_of_pos (d.rad_pos a)]
  have l : |d.tau a| ≤ 0.105 := abs_le.mpr ⟨(h.ta d).1, by linarith only [(h.ta d).2]⟩
  linarith only [mul_le_mul (h.Rmax d) r (abs_nonneg _) (by norm_num),
                  mul_le_mul l w.le (abs_nonneg _) (by norm_num)]

theorem vx (u v : ℝ) :
    d.ux (d.c*u-d.s*v) (d.s*u+d.c*v)=u ∧ d.vy (d.c*u-d.s*v) (d.s*u+d.c*v)=v :=
  d.polar u v

theorem interior_u (h : Angle a) {x y : ℝ} (w : |d.vy x y-d.V a| ≤ 0.44)
    (b : |d.ux x y-d.U a+d.tau a*(d.vy x y-d.V a)| < d.rad a/2) : a.Inn x y := by
  obtain ⟨i,j⟩ := h.transform d x y
  have p := d.rad_pos a
  have l : |dx a x y| < 1/2 := by
    apply lt_of_mul_lt_mul_left _ p.le
    rw [← abs_of_pos p, ← abs_mul, i, abs_of_pos p]
    linarith only [b]
  have r : dy a x y = d.rad a*(d.vy x y-d.V a)-d.tau a*dx a x y := by
    apply mul_left_cancel₀ p.ne'
    linear_combination j+d.tau a*i - (d.vy x y-d.V a)*d.rad_eq a
  refine ⟨l, ?_⟩
  change |dy a x y| < _
  rw [r]
  exact lt_of_le_of_lt (abs_sub _ _) (d.to_interior h l w)

theorem interior_v (h : Angle a) {x y : ℝ} (w : |d.ux x y-d.U a| ≤ 0.44)
    (b : |d.vy x y-d.V a-d.tau a*(d.ux x y-d.U a)| < d.rad a/2) : a.Inn x y := by
  obtain ⟨i,j⟩ := h.transform d x y
  have p := d.rad_pos a
  have l : |dy a x y| < 1/2 := by
    apply lt_of_mul_lt_mul_left _ p.le
    rw [← abs_of_pos p, ← abs_mul, j, abs_of_pos p]
    linarith only [b]
  have r : dx a x y = d.rad a*(d.ux x y-d.U a)+d.tau a*dy a x y := by
    apply mul_left_cancel₀ p.ne'
    linear_combination i-d.tau a*j - (d.ux x y-d.U a)*d.rad_eq a
  refine ⟨?_,l⟩
  change |dx a x y| < _
  rw [r]
  exact lt_of_le_of_lt (abs_add_le _ _) (d.to_interior h l w)

theorem tilt_small {z : ℝ} {d : Data} (h : Angle a) (w : |z| ≤ 0.44) :
    |d.tau a*z| ≤ 0.05 := by
  rw [abs_mul]
  have t : |d.tau a| ≤ 0.105 := abs_le.mpr ⟨(h.ta d).1, by linarith only [(h.ta d).2]⟩
  exact (mul_le_mul t w (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem intervals {m n p q R S : ℝ}
    (l : 1 ≤ R) (r : 1 ≤ S) (lr : m ≤ n)
    (u : |p| ≤ 0.05) (v : |q| ≤ 0.05)
    (apart : ∀ z : ℝ, |z-m-p| < R/2 → |z-n-q| < S/2 → False) :
    m+p+R/2 ≤ n+q-S/2 := by
  by_contra! h
  obtain ⟨z,b,c⟩ := exists_between (show max (m+p-R/2) (n+q-S/2) < min (m+p+R/2) (n+q+S/2) by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    have s := abs_le.mp u
    have t := abs_le.mp v
    constructor <;> constructor <;> linarith)
  rw [max_lt_iff] at b
  rw [lt_min_iff] at c
  exact apart z (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem cut_u {d : Data} {z u v U V : ℝ}
    (h : Angle a) (k : Angle b) (sep : Sep a b)
    (valid : |z-d.V a| ≤ 0.44 ∧ |z-d.V b| ≤ 0.44 ∧ d.U a ≤ d.U b) (dist : U-u=1) :
    (d.shifts a u v).A z + (d.shifts a u v).cost + (d.shifts b U V).cost ≤
      (d.shifts b U V).A z := by
  obtain ⟨w,w',lr⟩ := valid
  have neg (x : ℝ) (e : |x| ≤ 0.05) : |-x| ≤ 0.05 := by rwa [abs_neg]
  have g := intervals (d.rad_min a) (d.rad_min b) lr
    (neg _ (tilt_small h w)) (neg _ (tilt_small k w')) (by
      intro r l1 l2
      obtain ⟨s,t⟩ := d.vx r z
      apply sep.out h.unit k.unit (x:=d.c*r-d.s*z) (y:=d.s*r+d.c*z)
      · apply Sq.Inn.has
        exact d.interior_u h (by rwa [t]) (by simpa only [s,t,sub_neg_eq_add] using l1)
      exact d.interior_u k (by rwa [t]) (by simpa only [s,t,sub_neg_eq_add] using l2))
  simp only [Move.A,Move.cost,shifts]
  unfold rad at g
  linarith only [g,dist]

theorem cut_v {d : Data} {z u v U V : ℝ}
    (h : Angle a) (k : Angle b) (sep : Sep a b)
    (valid : |z-d.U a| ≤ 0.44 ∧ |z-d.U b| ≤ 0.44 ∧ d.V a ≤ d.V b) (dist : V-v=1) :
    (d.shifts a u v).B z + (d.shifts a u v).cost + (d.shifts b U V).cost ≤
      (d.shifts b U V).B z := by
  obtain ⟨w,w',lr⟩ := valid
  have g := intervals (d.rad_min a) (d.rad_min b) lr (tilt_small h w) (tilt_small k w') (by
    intro r l1 l2
    obtain ⟨s,t⟩ := d.vx z r
    apply sep.out h.unit k.unit (x:=d.c*z-d.s*r) (y:=d.s*z+d.c*r)
    · apply Sq.Inn.has
      exact d.interior_v h (by rwa [s]) (by rwa [s,t])
    exact d.interior_v k (by rwa [s]) (by rwa [s,t]))
  simp only [Move.B,Move.cost,shifts]
  unfold rad at g
  linarith only [g,dist]

end Domino.Eleven.Data
