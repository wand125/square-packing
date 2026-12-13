import GridChord

/-! One wall is closer than d. Outside the extent of the edge, the nearest
endpoint lies in the incircle; between its endpoints use the chord bound. -/
noncomputable section
namespace EquiGrid
variable {A B C D : ℝ}

theorem incircle (s : Frame A B C D)
    {a b : ℝ} (p : a^2+a*b+b^2 ≤ 1/4) :
    |A*a+B*b| ≤ 1/2 ∧ |C*a+D*b| ≤ 1/2 := by
  have h : (A*a+B*b)^2+(C*a+D*b)^2=a^2+a*b+b^2 := by
    linear_combination (a^2+a*b)*s.l + (b^2+a*b)*s.r - (a*b)*s.t
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith only [h,p,sq_nonneg (A*a+B*b),sq_nonneg (C*a+D*b)]

theorem end_dist {u y : ℝ} (h : 0 ≤ u) (k : u+y/2 ≤ 0)
    (w : half A C ≤ d+q*y) (e : A^2+C^2=1) :
    u^2+u*y+y^2 ≤ 1/4 := by
  have v : -(1/2) ≤ y := by
    apply le_of_mul_le_mul_left _ qpos
    linarith [halflo e,edgeRange]
  nlinarith only [v,h,k,mul_nonpos_of_nonneg_of_nonpos h (show u+y ≤ 0 by linarith)]

theorem edge {n : ℕ} (s : Frame A B C D)
    {x y z : ℝ} (sm : x+y+z=n) (a : 0 ≤ x) (c : 0 ≤ z) (b : y ≤ 0)
    (g : half A C ≤ d+q*y) : Marked n A B C D x y := by
  rcases le_total (x+y/2) 0 with l|l
  · refine ⟨0,0,n,by omega,?_⟩
    unfold At
    apply incircle s
    simp only [Nat.cast_zero]
    linarith only [end_dist a l g s.l]
  rcases le_or_gt (n:ℝ) (x+y/2) with r|r
  · refine ⟨n,0,0,by omega,?_⟩
    unfold At
    apply incircle s
    simp only [Nat.cast_zero]
    have p := end_dist c (show z+y/2 ≤ 0 by linarith) g s.l
    rw [← sm]
    linarith only [p]
  let i := ⌊x+y/2⌋₊
  have v : (i:ℝ) ≤ x+y/2 := Nat.floor_le l
  have h : x+y/2 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have j : i < n := by exact_mod_cast v.trans_lt r
  rcases two_marks s b g v h.le with u|u
  · exact ⟨i,0,n-i,by omega,by simpa only [Nat.cast_zero] using u⟩
  · exact ⟨i+1,0,n-(i+1),by omega,by simpa only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] using u⟩
end EquiGrid
