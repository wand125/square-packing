import MeshSide
import MeshChord

/-! Complete the top and bottom rows, including centers nearest either corner. -/
noncomputable section
namespace Stagger
variable {m : ℕ} {c s p x y j a : ℝ}

theorem span_range (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (fit : Range p c s (j-y)) (lo : a ≤ x) (hi : x ≤ a+1) :
    At c s p x y a j ∨ At c s p x y (a+1) j := by
  unfold At
  rw [show p*(a-x) = -(p*(x-a)) by ring]
  exact chord_hit unit (mul_nonneg p0.le (sub_nonneg.mpr lo))
    (mul_nonneg p0.le (sub_nonneg.mpr hi)) (by ring) p1 fit

theorem span (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (fit : |j-y| ≤ d-h c s) (lo : a ≤ x) (hi : x ≤ a+1) :
    At c s p x y a j ∨ At c s p x y (a+1) j := by
  exact span_range unit p0 p1 (ok_range unit p1 fit) lo hi

theorem strip_A_range (m2 : 2 ≤ m) (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (left : h c s ≤ p*x) (right : h c s ≤ p*(m-x))
    (fit : Range p c s (j-y)) (dy : |j-y| < 1-h c s) :
    AR m c s p x y j := by
  rcases le_or_gt x 1 with a|a
  · refine ⟨1,by omega,by omega,?_⟩
    rw [At,Nat.cast_one]
    apply corner unit _ dy
    rw [abs_of_nonneg (mul_nonneg p0.le (sub_nonneg.mpr a))]
    linarith only [left,p1]
  rcases le_or_gt ((m:ℝ)-1) x with b|b
  · refine ⟨m-1,by omega,by omega,?_⟩
    rw [At,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
    apply corner unit _ dy
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos p0.le (sub_nonpos.mpr b))]
    linarith only [right,p1]
  let i := ⌊x⌋₊
  have l : (i:ℝ) ≤ x := Nat.floor_le (by linarith only [a])
  have r : x < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have i0 : 0 < i := by exact_mod_cast (by linarith only [a,r] : (0:ℝ) < i)
  have im : i+1 < m := by exact_mod_cast (by linarith only [b,l] : (i:ℝ)+1 < m)
  rcases span_range unit p0 p1 fit l r.le with a|a
  · exact ⟨i,i0,by omega,a⟩
  · exact ⟨i+1,by omega,im,by simpa only [Nat.cast_add,Nat.cast_one]⟩

theorem strip_A (m2 : 2 ≤ m) (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (left : h c s ≤ p*x) (right : h c s ≤ p*(m-x)) (fit : |j-y| ≤ d-h c s) :
    AR m c s p x y j := by
  exact strip_A_range m2 unit p0 p1 left right (ok_range unit p1 fit) (by linarith only [fit,dhi])

theorem strip_B (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (left : h c s ≤ p*x) (right : h c s ≤ p*(m-x)) (fit : |j-y| ≤ d-h c s) :
    BR m c s p x y j := by
  have x0 := strict_wall unit p0 p1 left
  have x1 := strict_wall unit p0 p1 right
  let i := ⌊x-1/2⌋₊
  have l : (i:ℝ) ≤ x-1/2 := Nat.floor_le (by linarith only [x0])
  have r : x-1/2 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have im : i+1 < m := by exact_mod_cast (by linarith only [x1,l] : (i:ℝ)+1 < m)
  rcases span (a:=i+1/2) (x:=x) unit p0 p1 fit
      (by linarith only [l]) (by linarith only [r]) with a|a
  · exact ⟨i,by omega,a⟩
  · refine ⟨i+1,im,?_⟩
    rw [Nat.cast_add,Nat.cast_one,show (i:ℝ)+1+1/2 = i+1/2+1 by ring]
    exact a

end Stagger
