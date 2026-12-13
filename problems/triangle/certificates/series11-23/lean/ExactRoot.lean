import GridBound

/-! An integer representation of the real numbers needed by the witness. -/
namespace EquiGrid.Witness

structure Root where
  a : Int
  b : Int

namespace Root

def add (x y : Root) : Root := ⟨x.a+y.a,x.b+y.b⟩
def neg (x : Root) : Root := ⟨-x.a,-x.b⟩
def mul (x y : Root) : Root := ⟨x.a*y.a+3*x.b*y.b,x.a*y.b+x.b*y.a⟩
def sm (x : Root) (k : Int) : Root := ⟨k*x.a,k*x.b⟩
def ofInt (n : Int) : Root := ⟨n,0⟩

def nn (x : Root) : Bool :=
  if 0 ≤ x.b then decide (0 ≤ x.a ∨ x.a*x.a ≤ 3*x.b*x.b)
  else decide (0 ≤ x.a ∧ 3*x.b*x.b ≤ x.a*x.a)
def mag (x : Root) : Root := if x.nn then x else x.neg

noncomputable def val (x : Root) := (x.a:ℝ)+x.b*Real.sqrt 3

theorem nn_iff (x : Root) : x.nn = true ↔ 0 ≤ x.val := by
  have e : ((x.b:ℝ)*Real.sqrt 3)^2=3*x.b*x.b := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have s := Real.sqrt_nonneg 3
  unfold nn val
  split
  · rename_i k
    have h : 0 ≤ (x.b:ℝ)*Real.sqrt 3 := mul_nonneg (by exact_mod_cast k) s
    rw [decide_eq_true_eq]
    have a : (0 ≤ x.a ∨ x.a*x.a ≤ 3*x.b*x.b) ↔
        (0 ≤ (x.a:ℝ) ∨ (x.a:ℝ)*x.a ≤ 3*x.b*x.b) := by norm_cast
    rw [a]
    constructor
    · rintro (p|p) <;> nlinarith
    · intro r
      rcases le_total 0 (x.a:ℝ) with v|v
      · exact .inl v
      · exact .inr (by nlinarith)
  · rename_i k
    have h : (x.b:ℝ)*Real.sqrt 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_le.mp k).le) s
    rw [decide_eq_true_eq]
    have a : (0 ≤ x.a ∧ 3*x.b*x.b ≤ x.a*x.a) ↔
        (0 ≤ (x.a:ℝ) ∧ 3*(x.b:ℝ)*x.b ≤ (x.a:ℝ)*x.a) := by norm_cast
    rw [a]
    constructor
    · rintro ⟨p,v⟩
      nlinarith
    · intro r
      exact ⟨by linarith,by nlinarith⟩

@[simp] theorem va (x y : Root) : (x.add y).val = x.val+y.val := by
  simp [add,val]; ring

@[simp] theorem vn (x : Root) : x.neg.val = -x.val := by simp [neg,val]; ring
@[simp] theorem vi (x : Int) : (ofInt x).val = x := by simp [ofInt,val]
@[simp] theorem vs (x : Root) (k : Int) : (x.sm k).val = k*x.val := by
  simp [sm,val]; ring

@[simp] theorem vm (x y : Root) : (x.mul y).val = x.val*y.val := by
  simp [mul,val]
  linear_combination -(x.b:ℝ)*y.b*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

@[simp] theorem vmag (x : Root) : x.mag.val = |x.val| := by
  unfold mag
  split
  · rename_i h
    rw [abs_of_nonneg ((nn_iff x).mp h)]
  · rename_i h
    rw [nn_iff] at h
    rw [vn,abs_of_neg (not_le.mp h)]

end Root
end EquiGrid.Witness
