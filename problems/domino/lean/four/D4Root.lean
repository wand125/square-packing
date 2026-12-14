import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An elementary minimization with exact arithmetic. This module has no
dependency on square-packing code or on a geometric separation theorem. -/
noncomputable section
namespace DominoFour

def P (r : ℝ) := r^3-5*r^2-r+1
def V (r : ℝ) := (-3*r^2+11*r+6)/5
def cubic (x : ℝ) := 5*x^3+8*x^2-32*x-4

def N (t : ℝ) := 2*(1+2*t-t^2)*(1+t)^2
def D (t : ℝ) := (1+2*t-t^2)^2+4*t^2

def Root (r : ℝ) : Prop := 9/25 ≤ r ∧ r ≤ 37/100 ∧ P r = 0

theorem exists_root : ∃ r : ℝ, Root r := by
  have h : Continuous P := by unfold P; fun_prop
  obtain ⟨r,⟨a,b⟩,e⟩ := intermediate_value_Icc'
    (show (9:ℝ)/25 ≤ 37/100 by norm_num) h.continuousOn
    (show (0:ℝ) ∈ Set.Icc (P (37/100)) (P (9/25)) by norm_num [P])
  exact ⟨r,a,b,e⟩

variable {r t : ℝ}

theorem Root.range (h : Root r) : 0 < r ∧ r < 1 := by
  exact ⟨by linarith only [h.1],by linarith only [h.2.1]⟩

theorem Root.vrange (h : Root r) : 19/10 < V r ∧ V r < 2 := by
  unfold V
  constructor <;> nlinarith only [h.1,h.2.1,h.range.1]

theorem Root.cubic_zero (h : Root r) : cubic (V r) = 0 := by
  have p := h.2.2
  unfold cubic V
  unfold P at p
  linear_combination (-(27*r^3-162*r^2+72*r+556)/25)*p

theorem Root.greatest (h : Root r) : IsGreatest {x | cubic x = 0} (V r) := by
  refine ⟨h.cubic_zero,?_⟩
  intro x e
  change cubic x = 0 at e
  by_contra! bad
  have w : 0 < 5*(x^2+x*V r+(V r)^2)+8*(x+V r)-32 := by
    nlinarith only [bad,h.vrange.1]
  have pos := mul_pos (sub_pos.mpr bad) w
  have f : (x-V r)*(5*(x^2+x*V r+(V r)^2)+8*(x+V r)-32) = cubic x - cubic (V r) := by
    unfold cubic
    ring
  rw [f,e,h.cubic_zero] at pos
  linarith only [pos]

def Q0 (r : ℝ) := (7*r^2-39*r+16)/5
def Q1 (r : ℝ) := 2*(3*r^2-16*r+9)/5
def Q (r t : ℝ) := (1-t)*Q0 r+t*Q1 r+(2+V r)*t*(1-t)

theorem Root.factor (h : Root r) (t : ℝ) : N t - V r * D t = (t-r)^2 * Q r t := by
  have p := h.2.2
  unfold P at p
  unfold Q Q0 Q1 N D V
  linear_combination ((-3*r*t^2+4*r*t-7*r+6*t^3-12*t^2+16*t+4)/5)*p

theorem Root.qpos (h : Root r) (lo : 0 < t) (hi : t < 1) : 0 < Q r t := by
  have a : 0 < Q0 r := by unfold Q0; nlinarith only [sq_nonneg r,h.2.1]
  have b : 0 < Q1 r := by unfold Q1; nlinarith only [sq_nonneg r,h.2.1]
  have c : 0 < V r := by linarith only [h.vrange.1]
  have d : 0 < 1-t := sub_pos.mpr hi
  unfold Q
  positivity

theorem dpos (lo : 0 < t) : 0 < D t := by unfold D; positivity

theorem Root.minimum (h : Root r) (lo : 0 < t) (hi : t < 1) : V r ≤ N t/D t := by
  rw [le_div_iff₀ (dpos lo),← sub_nonneg,h.factor]
  exact mul_nonneg (sq_nonneg _) (h.qpos lo hi).le

theorem Root.attained (h : Root r) : N r = V r * D r := by
  have k := h.factor r
  rw [sub_self] at k
  linarith only [k]

theorem Root.minimum_on_interval (h : Root r) :
    IsLeast ((fun t => N t/D t) '' Set.Ioo (0:ℝ) 1) (V r) := by
  constructor
  · exact ⟨r,h.range,(div_eq_iff (dpos h.range.1).ne').mpr h.attained⟩
  · rintro _ ⟨t,⟨l,u⟩,rfl⟩
    exact h.minimum l u

theorem Root.unique_min (h : Root r) (lo : 0 < t) (hi : t < 1)
    (e : N t / D t = V r) : t = r := by
  have g := h.factor t
  rw [(div_eq_iff (dpos lo).ne').mp e,sub_self] at g
  have z := (mul_eq_zero.mp g.symm).resolve_right (h.qpos lo hi).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)

theorem cubic_mono {x y : ℝ} (a : 19/10 ≤ x) (b : x ≤ y) : cubic x ≤ cubic y := by
  have w : 0 ≤ 5*(y^2+y*x+x^2)+8*(y+x)-32 := by nlinarith only [a,b]
  have f : cubic y - cubic x = (y-x)*(5*(y^2+y*x+x^2)+8*(y+x)-32) := by unfold cubic; ring
  exact sub_nonneg.mp (by rw [f]; exact mul_nonneg (sub_nonneg.mpr b) w)

theorem Root.enclosure (h : Root r) :
    1930283306714/10^12 < V r ∧ V r < 1930283306715/10^12 := by
  constructor
  · by_contra! k
    have f := cubic_mono h.vrange.1.le k
    rw [h.cubic_zero] at f
    norm_num [cubic] at f
  · by_contra! k
    have f := cubic_mono (by norm_num : (19:ℝ)/10 ≤ 1930283306715/10^12) k
    rw [h.cubic_zero] at f
    norm_num [cubic] at f

end DominoFour
