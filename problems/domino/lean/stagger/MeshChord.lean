import MeshBase
noncomputable section
namespace Stagger
/-! Criss-cross case at a horizontal line, as in Friedman's DS7, Lemma 2.
The two successive points are strictly less than one unit apart. -/
def Range (p c s e : ℝ) := |e| < 1/2 ∧ p*|c| *|s| + |e| < h c s
variable {c s p u v e : ℝ}

theorem near (u0 : 0 ≤ u) (v0 : 0 ≤ v) (sum : u+v<1) (k : |e| < 1/2) (t : |c| ≤ 1)
    (a : 1/2 ≤ |c*(-u)+e|) (b : 1/2 ≤ |c*v+e|) : False := by
  rw [abs_lt] at k
  rw [le_abs] at a b
  rw [abs_le] at t
  rcases le_total 0 c with z|z
  · rcases a with l|l <;> rcases b with r|r <;>
      nlinarith [mul_nonneg z u0,mul_nonneg z v0,mul_le_mul_of_nonneg_left sum.le z,
        mul_lt_mul_of_pos_left sum (show 0 < (1:ℝ) by norm_num),
        mul_le_mul_of_nonneg_right t.2 (show 0 ≤ u+v by linarith)]
  · rcases a with l|l <;> rcases b with r|r <;>
      nlinarith [mul_nonpos_of_nonpos_of_nonneg z u0,mul_nonpos_of_nonpos_of_nonneg z v0,
        mul_le_mul_of_nonneg_right t.1 (show 0 ≤ u+v by linarith)]

theorem cross (x : 0 ≤ c) (y : 0 ≤ s) (t : c^2+s^2=1)
    (k : (u+v)*c*s + e < (c+s)/2)
    (l : 1/2 ≤ c*u+s*e) (r : 1/2 ≤ s*v+c*e) : False := by
  linarith only [mul_le_mul_of_nonneg_right l y,mul_le_mul_of_nonneg_right r x,
    congrArg (fun z => z*e) t,k]

theorem chord_hit (t : c^2+s^2=1)
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (sm : u+v=p) (p1 : p<1) (fit : Range p c s e) :
    Hit c s (-u) e ∨ Hit c s v e := by
  have x : |c| ≤ 1 := comp t
  have y : |s| ≤ 1 := comp (by linarith : s^2+c^2=1)
  have kx : |c*e|<1/2 := by rw [abs_mul]; linarith [fit.1,mul_le_mul_of_nonneg_right x (abs_nonneg e)]
  have ky : |s*e|<1/2 := by rw [abs_mul]; linarith [fit.1,mul_le_mul_of_nonneg_right y (abs_nonneg e)]
  have z : |c|^2+|s|^2=1 := by rw [sq_abs,sq_abs,t]
  have z' : |s|^2+|c|^2=1 := by linarith
  have k := fit.2
  unfold h at k
  by_contra bad
  simp only [Hit,not_or,not_and_or,not_lt] at bad
  rcases bad with ⟨a|a,b|b⟩
  · exact near u0 v0 (by linarith) ky x a b
  · have f := a.trans (abs_add_le _ _)
    have g := b.trans (abs_add_le _ _)
    rw [abs_mul,abs_neg,abs_of_nonneg u0,abs_mul] at f
    rw [abs_mul,abs_neg,abs_of_nonneg v0,abs_mul] at g
    exact cross (abs_nonneg c) (abs_nonneg s) z (by rwa [sm]) f g
  · have f := a.trans (abs_add_le _ _)
    have g := b.trans (abs_add_le _ _)
    rw [abs_mul,abs_neg,abs_neg,abs_of_nonneg u0,abs_mul] at f
    rw [abs_mul,abs_of_nonneg v0,abs_mul] at g
    exact cross (abs_nonneg s) (abs_nonneg c) z' (by rw [sm]; linarith) f g
  · exact near u0 v0 (by linarith) kx (by rwa [abs_neg]) a b

theorem pitch (t : c^2+s^2=1) (p1 : p < 1) :
    d < |c|+|s|-p*|c| *|s| := by
  have a := abs_nonneg c
  have b := abs_nonneg s
  have t' : |c|^2+|s|^2=1 := by rw [sq_abs,sq_abs,t]
  have lo : 1 ≤ |c|+|s| := by nlinarith [mul_nonneg a b]
  have rt := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hi : |c|+|s| ≤ Real.sqrt 2 := by
    nlinarith [sq_nonneg (|c|-|s|),Real.sqrt_nonneg 2]
  have g : d ≤ |c|+|s|-|c| * |s| := by
    unfold d
    linarith only [t',rt,mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ Real.sqrt 2+(|c|+|s|)-2 by linarith)]
  rcases eq_or_lt_of_le (mul_nonneg a b) with h0|h0
  · rw [mul_assoc,← h0]
    linarith [dhi]
  linarith only [g,mul_lt_mul_of_pos_right p1 h0]

theorem ok_range (t : c^2+s^2=1) (p1 : p<1) (b : |e| ≤ d-h c s) :
    Range p c s e := by
  refine ⟨by linarith only [halflo t,dhi,b],?_⟩
  unfold h at *
  linarith only [b,pitch t p1]

theorem corner (t : c^2+s^2=1) (x : |u| < 1-h c s) (y : |v| < 1-h c s) :
    Hit c s u v := by
  have est : (|c|+|s|)*(1-h c s) ≤ 1/2 := by
    unfold h
    nlinarith [sq_nonneg (|c|+|s|-1)]
  have a : 0 < |c|+|s| := by unfold h at *; linarith [show 1/2 ≤ (|c|+|s|)/2 from halflo t]
  constructor
  · apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    rcases lt_or_ge 0 (|c|) with i|i
    · linarith only [est,mul_lt_mul_of_pos_left x i,mul_le_mul_of_nonneg_left y.le (abs_nonneg s)]
    linarith only [est,mul_lt_mul_of_pos_left y (show 0 < |s| by linarith),
      mul_le_mul_of_nonneg_left x.le (abs_nonneg c)]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_neg,abs_mul]
  rcases lt_or_ge 0 (|c|) with i|i
  · linarith only [est,mul_lt_mul_of_pos_left y i,mul_le_mul_of_nonneg_left x.le (abs_nonneg s)]
  linarith only [est,mul_lt_mul_of_pos_left x (show 0 < |s| by linarith),
    mul_le_mul_of_nonneg_left y.le (abs_nonneg c)]

end Stagger
