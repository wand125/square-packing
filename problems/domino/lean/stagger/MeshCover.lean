import MeshOutside

/-! Indices 0 through k cover the whole rectangle. -/
noncomputable section
namespace Stagger
variable {m k : ℕ} {c s p x y : ℝ}

def GoodRow (m : ℕ) (c s p x y : ℝ) (j : ℕ) : Prop :=
  if j%2=0 then AR m c s p x y (d+j*q) else BR m c s p x y (d+j*q)

theorem middle (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (left : h c s ≤ p*x) (right : h c s ≤ p*(m-x))
    (lo : d < y) (hi : y ≤ d+k*q) :
    ∃ j : ℕ, j ≤ k ∧ GoodRow m c s p x y j := by
  induction k with
  | zero =>
    push_cast at hi
    linarith only [lo,hi]
  | succ k ih =>
    rcases le_total y (d+k*q) with a|a
    · obtain ⟨j,l,w⟩ := ih a
      exact ⟨j,by omega,w⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hi
    by_cases even : k%2 = 0
    · have odd : (k+1)%2 ≠ 0 := by omega
      rcases between unit p0 p1 left right a hi with w|w
      · exact ⟨k,by omega,by simpa only [GoodRow,if_pos even]⟩
      · refine ⟨k+1,le_rfl,?_⟩
        rw [GoodRow,if_neg odd,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
        exact w
    · have ev : (k+1)%2 = 0 := by omega
      rcases reversed_between unit p0 p1 left right a hi with w|w
      · exact ⟨k,by omega,by simpa only [GoodRow,if_neg even]⟩
      · refine ⟨k+1,le_rfl,?_⟩
        rw [GoodRow,if_pos ev,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
        exact w

theorem capture (m2 : 2 ≤ m) (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (left : h c s ≤ p*x) (right : h c s ≤ p*(m-x)) (lo : h c s ≤ y)
    (hi : y + h c s ≤ 2*d+k*q) :
    ∃ j : ℕ, j ≤ k ∧ GoodRow m c s p x y j := by
  rcases le_or_gt y d with a|a
  · refine ⟨0,by omega,?_⟩
    simp only [GoodRow,Nat.zero_mod,↓reduceIte,Nat.cast_zero,zero_mul,add_zero]
    apply strip_A m2 unit p0 p1 left right
    rw [abs_of_nonneg (sub_nonneg.mpr a)]
    linarith only [lo]
  rcases le_total y (d+k*q) with b|b
  · exact middle unit p0 p1 left right a b
  have fit : |d+k*q-y| ≤ d-h c s := by
    rw [abs_of_nonpos (sub_nonpos.mpr b)]
    linarith only [hi]
  refine ⟨k,le_rfl,?_⟩
  unfold GoodRow
  split
  · exact strip_A m2 unit p0 p1 left right fit
  · exact strip_B unit p0 p1 left right fit

end Stagger
