import DomPotentialBase

noncomputable section
namespace Domino.Row
open Tn5

def δ : ℝ := cut - 1
def B (m : ℝ) := min (141*m/400) (min (9*m/40+17/400) Cpot)

theorem δrange : 0.121 < δ ∧ δ < 0.122 := by
  unfold δ
  constructor <;> linarith [cut_range.1,cut_range.2]

theorem δexact : Real.sqrt 2 - 2*δ = 1+Cpot := by
  unfold δ cut D Cpot
  ring

theorem Cpos : 0 < Cpot := by linarith [Cpot_range.1]

theorem Bnonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ B m := by
  exact le_min (by positivity) (le_min (by positivity) Cpos.le)

theorem Bfirst (m : ℝ) : B m ≤ 141*m/400 := min_le_left _ _
theorem Bsecond (m : ℝ) : B m ≤ 9*m/40+17/400 :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem Blast (m : ℝ) : B m ≤ Cpot :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem Bmono {m n : ℝ} (hmn : m ≤ n) : B m ≤ B n := by
  exact le_min (by linarith [Bfirst m]) (le_min (by linarith [Bsecond m]) (Blast m))

theorem Bsub {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) : B (m+n) ≤ B m+B n := by
  have c := Cpos
  conv_rhs => unfold B
  simp only [add_min, min_add, le_min_iff]
  repeat' constructor
  all_goals linarith [Bfirst (m+n),Bsecond (m+n),Blast (m+n)]

theorem Bsmall {m : ℝ} (hm : m ≤ 1/3) : B m = 141*m/400 := by
  unfold B
  exact min_eq_left (le_min (by linarith) (by linarith [Cpot_range.1]))

theorem Blarge {m : ℝ} (hm : 1/3 ≤ m) : B m = min (9*m/40+17/400) Cpot := by
  unfold B
  exact min_eq_right ((min_le_left _ _).trans (by linarith))

theorem Fn {m : ℝ} (hm : 0 ≤ m) : Fpot (-m) = B m := by
  simp [Fpot, neg_nonpos.mpr hm, B]

theorem Fp {m : ℝ} (hm : 0 ≤ m) (h : m ≤ 3) : Fpot m = 0 := by
  rcases hm.eq_or_lt with e|e
  · rw [← e,Fpot_zero]
  · simp [Fpot,not_le.mpr e,h]

theorem Ft {m : ℝ} (hm : 3 < m) : Fpot m = -Cpot := by
  simp [Fpot,not_le.mpr hm,show ¬ m ≤ 0 by linarith]

theorem Fbound (m : ℝ) : -Cpot ≤ Fpot m ∧ Fpot m ≤ Cpot := by
  rcases le_or_gt m 0 with h|h
  · have hn := Fn (m:=-m) (by linarith)
    rw [neg_neg] at hn
    rw [hn]
    exact ⟨by linarith [Bnonneg (show 0 ≤ -m by linarith),Cpos], Blast _⟩
  rcases le_or_gt m 3 with t|t
  · rw [Fp h.le t]
    constructor <;> linarith [Cpos]
  rw [Ft t]
  exact ⟨le_rfl,by linarith [Cpos]⟩

theorem Fp_le {m : ℝ} (h : 0 ≤ m) : Fpot m ≤ 0 := by
  rcases le_or_gt m 3 with t|t
  · exact (Fp h t).le
  rw [Ft t]
  linarith [Cpos]

theorem Fanti {u v : ℝ} (h : v ≤ u) : Fpot u ≤ Fpot v := by
  rcases le_or_gt v 0 with s|s
  · have e := Fn (m:=-v) (by linarith)
    rw [neg_neg] at e
    rw [e]
    rcases le_or_gt u 0 with t|t
    · have d := Fn (m:=-u) (by linarith)
      rw [neg_neg] at d
      rw [d]
      exact Bmono (by linarith)
    exact (Fp_le t.le).trans (Bnonneg (by linarith))
  rcases le_or_gt v 3 with t|t
  · rw [Fp s.le t]
    exact Fp_le (s.le.trans h)
  rw [Ft t,Ft (t.trans_le h)]

end Domino.Row
