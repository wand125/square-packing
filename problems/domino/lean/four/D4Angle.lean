import D4Root
import Mathlib.Tactic.FieldSimp

/-! Conversion between the exact tangent parameter and the separating line
condition in Evan Daniel's rect4_lower and rect4_friedman. -/
noncomputable section
namespace DominoFour

def co (t : ℝ) := (1-t^2)/(1+t^2)
def si (t : ℝ) := 2*t/(1+t^2)
def gap (C S H : ℝ) := 2*C*(S-C)+2*(1+C+S-H)+C^2*H-S*C*(2*H)

variable {r t H C S : ℝ}

theorem trig (lo : 0 < t) (hi : t < 1) : 0 < co t ∧ 0 < si t ∧ co t ^2+si t ^2=1 := by
  have e : 0 < 1-t^2 := by nlinarith only [lo,hi]
  unfold co si
  refine ⟨by positivity,by positivity,?_⟩
  field_simp
  ring

theorem half_parameter (c : 0 < C) (s : 0 < S) (e : C^2+S^2=1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ co t = C ∧ si t = S := by
  let t := S/(1+C)
  have ht : 0 < t := by unfold t; positivity
  have hi : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [c,e,sq_nonneg C]
  have p : 0 < 1+t^2 := by positivity
  have f : (1+C)*(1+t^2) = 2 := by
    unfold t
    field_simp
    linarith only [e]
  refine ⟨t,ht,hi,?_,?_⟩
  · rw [co,div_eq_iff p.ne']
    linarith only [f]
  · rw [si,div_eq_iff p.ne']
    have j : S = (1+C)*t := by unfold t; field_simp
    linear_combination -t*f - (1+t^2)*j

theorem gap_factor (t H : ℝ) :
    (1+t^2)^2 * gap (co t) (si t) H = N t - H*D t := by
  unfold gap co si N D
  field_simp
  ring

theorem Root.angle_lower (h : Root r) (c : 0 < C) (s : 0 < S) (e : C^2+S^2=1)
    (g : 2*C*(S-C)+2*(1+C+S-H)+C^2*H ≤ S*C*(2*H)) : V r ≤ H := by
  obtain ⟨t,lo,hi,rfl,rfl⟩ := half_parameter c s e
  have d : gap (co t) (si t) H ≤ 0 := sub_nonpos.mpr g
  have f := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+t^2)) d
  rw [gap_factor] at f
  exact (h.minimum lo hi).trans ((div_le_iff₀ (dpos lo)).mpr (sub_nonpos.mp f))

theorem Root.angle_upper (h : Root r) :
    2*co r*(si r-co r)+2*(1+co r+si r-V r)+co r^2*V r ≤ si r*co r*(2*V r) := by
  have e := gap_factor r (V r)
  rw [h.attained,sub_self] at e
  have f := (mul_eq_zero.mp e).resolve_left (by positivity)
  exact (sub_eq_zero.mp f).le

end DominoFour
