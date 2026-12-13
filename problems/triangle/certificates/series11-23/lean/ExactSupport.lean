import ExactData

/-! A checked upper endpoint for a projection of the whole closed square. -/
noncomputable section
namespace EquiGrid.Witness

theorem component {w : ℝ} (a : ℝ) (h : |w| ≤ 1/2) :
    2*a*w ≤ |a| := by
  have r := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  rw [← abs_mul] at r
  linarith only [r,le_abs_self (a*w)]

theorem support_bound (P : Square) (a b : ℝ) {z : ℝ × ℝ} (h : z ∈ P.box 1) :
    2*(a*z.1+b*z.2) ≤ 2*(a*P.x+b*P.y) +
      (|a*P.c+b*P.s|+|b*P.c-a*P.s|) := by
  have e : a*(z.1-P.x)+b*(z.2-P.y) =
      (a*P.c+b*P.s)*(P.c*(z.1-P.x)+P.s*(z.2-P.y))+
      (b*P.c-a*P.s)*(-P.s*(z.1-P.x)+P.c*(z.2-P.y)) := by
    linear_combination -(a*(z.1-P.x)+b*(z.2-P.y))*P.unit
  linarith only [e,component (a*P.c+b*P.s) h.1,component (b*P.c-a*P.s) h.2]

namespace Tile
variable {P : Tile}

theorem coordinate (v : P.valid=true) (a b : Root) :
    (P.high a b).val = P.d * (2*(a.val*P.square.x+b.val*P.square.y) +
      (|a.val*P.square.c+b.val*P.square.s|+|b.val*P.square.c-a.val*P.square.s|)) := by
  have h := (positive v).ne'
  have eq (t : ℝ) : (P.d:ℝ)*|t|=|P.d*t| := by rw [abs_mul,abs_of_pos (positive v)]
  simp only [high,Root.va,Root.vm,Root.vs,Root.vmag,square,dif_pos v,Int.cast_ofNat,Int.cast_neg]
  rw [mul_add (P.d:ℝ),mul_add (P.d:ℝ) (|_|),eq,eq]
  congr 1
  · field_simp
  · congr 2 <;> field_simp
    ring

theorem upper (v : P.valid=true) (a b : Root) {z : ℝ × ℝ}
    (h : z ∈ P.square.box 1) :
    P.d * (2*(a.val*z.1+b.val*z.2)) ≤ (P.high a b).val := by
  rw [coordinate v]
  exact mul_le_mul_of_nonneg_left (support_bound _ _ _ h) (positive v).le

theorem wall (v : P.valid=true) (a b : Root) {t : ℝ}
    (k : (P.high a b).val ≤ P.d*(2*t))
    {z : ℝ × ℝ} (h : z ∈ P.square.box 1) : a.val*z.1+b.val*z.2 ≤ t := by
  have g := le_of_mul_le_mul_left ((upper v a b h).trans k) (positive v)
  linarith only [g]

theorem contained (v : P.valid=true) : P.square.box 1 ⊆ Triangle (11+2/Real.sqrt 3) := by
  have u := v
  simp only [valid,Bool.and_eq_true,Root.nn_iff,Root.vn,Root.va,Root.vs] at u
  intro z h
  have r : 0 < Real.sqrt 3 := by positivity
  have a := wall v ⟨0,0⟩ ⟨-1,0⟩ (t:=0) (by linarith only [u.1.1.2]) h
  have b := wall v ⟨0,-1⟩ ⟨1,0⟩ (t:=0) (by linarith only [u.1.2]) h
  have c := wall v ⟨0,1⟩ ⟨1,0⟩ (t:=2+11*Real.sqrt 3) (by
    have l : (⟨4,22⟩ : Root).val = 4+22*Real.sqrt 3 := by norm_num [Root.val]
    rw [l] at u
    linarith only [u.2]) h
  norm_num [Root.val] at a b c
  have w : q*(11+2/Real.sqrt 3)=(2+11*Real.sqrt 3)/2 := by
    unfold q
    field_simp
    ring
  simp only [Triangle, Set.mem_setOf_eq,w]
  unfold q
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

end Tile
end EquiGrid.Witness
