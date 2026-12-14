import MeshCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp

/-! The geometric statement uses arbitrary real centers and arbitrary unit
directions. Closed squares may touch. Only the topological interiors are
required to be disjoint. -/
noncomputable section
namespace Stagger

structure Square where
  x : ℝ
  y : ℝ
  c : ℝ
  s : ℝ
  unit : c^2+s^2=1

def rotate (x y θ : ℝ) : Square :=
  ⟨x,y,Real.cos θ,Real.sin θ,Real.cos_sq_add_sin_sq θ⟩

def Rectangle (W H : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 W ×ˢ Set.Icc 0 H

def Square.box (P : Square) (a : ℝ) : Set (ℝ × ℝ) :=
  {p | |P.c*(p.1-P.x)+P.s*(p.2-P.y)| ≤ a/2 ∧
       |-P.s*(p.1-P.x)+P.c*(p.2-P.y)| ≤ a/2}

def Packing {ι : Type} (a W H : ℝ) (S : ι → Square) : Prop :=
  (∀ i, (S i).box a ⊆ Rectangle W H) ∧
  ∀ i j, i ≠ j → Disjoint (interior ((S i).box a)) (interior ((S j).box a))

theorem inside (P : Square) {a X Y : ℝ}
    (u : |P.c*(X-P.x)+P.s*(Y-P.y)| < a/2)
    (v : |-P.s*(X-P.x)+P.c*(Y-P.y)| < a/2) :
    (X,Y) ∈ interior (P.box a) := by
  let U : ℝ × ℝ → ℝ := fun p => |P.c*(p.1-P.x)+P.s*(p.2-P.y)|
  let V : ℝ × ℝ → ℝ := fun p => |-P.s*(p.1-P.x)+P.c*(p.2-P.y)|
  have cu : Continuous U := by unfold U; fun_prop
  have cv : Continuous V := by unfold V; fun_prop
  have h := (isOpen_lt cu (continuous_const (y:=a/2))).inter
    (isOpen_lt cv (continuous_const (y:=a/2)))
  have sub : {p | U p < a/2} ∩ {p | V p < a/2} ⊆ P.box a := by
    intro p hp
    exact ⟨le_of_lt hp.1,le_of_lt hp.2⟩
  exact interior_maximal sub h ⟨u,v⟩

theorem corner_in (P : Square) {a u v : ℝ} (g : |u| ≤ a/2) (h : |v| ≤ a/2) :
    (P.x+P.c*u-P.s*v,P.y+P.s*u+P.c*v) ∈ P.box a := by
  have r : P.c*(P.x+P.c*u-P.s*v-P.x)+P.s*(P.y+P.s*u+P.c*v-P.y) = u := by
    linear_combination u*P.unit
  have t : -P.s*(P.x+P.c*u-P.s*v-P.x)+P.c*(P.y+P.s*u+P.c*v-P.y) = v := by
    linear_combination v*P.unit
  exact ⟨by dsimp; rw [r]; exact g,by dsimp; rw [t]; exact h⟩

theorem support {a w u v : ℝ} (ha : 0 < a)
    (f : ∀ x y : ℝ, |x| ≤ a/2 → |y| ≤ a/2 → 0 ≤ w+u*x+v*y) :
    a*h u v ≤ w := by
  have h : |a/2| ≤ a/2 := le_of_eq (abs_of_pos (by positivity))
  have g : |-(a/2)| ≤ a/2 := by rw [abs_neg]; exact h
  unfold Stagger.h
  rcases le_total 0 u with s|s <;> rcases le_total 0 v with t|t
  · rw [abs_of_nonneg s,abs_of_nonneg t]
    linarith only [f _ _ g g]
  · rw [abs_of_nonneg s,abs_of_nonpos t]
    linarith only [f _ _ g h]
  · rw [abs_of_nonpos s,abs_of_nonneg t]
    linarith only [f _ _ h g]
  · rw [abs_of_nonpos s,abs_of_nonpos t]
    linarith only [f _ _ h h]

theorem walls {P : Square} {a W H : ℝ} (ha : 0 < a) (f : P.box a ⊆ Rectangle W H) :
    a*h P.c P.s ≤ P.x ∧ a*h P.c P.s ≤ W-P.x ∧
    a*h P.c P.s ≤ P.y ∧ a*h P.c P.s ≤ H-P.y := by
  have g (x y : ℝ) (u : |x| ≤ a/2) (v : |y| ≤ a/2) :=
    f (corner_in P u v)
  simp only [Rectangle,Set.mem_prod,Set.mem_Icc] at g
  refine ⟨support ha ?_,support ha ?_,support ha ?_,support ha ?_⟩
  · intro x y i j
    linarith only [(g x (-y) i (by rwa [abs_neg])).1.1]
  · intro x y i j
    linarith only [(g (-x) y (by rwa [abs_neg]) j).1.2]
  · intro x y i j
    linarith only [(g y x j i).2.1]
  · intro x y i j
    linarith only [(g (-y) (-x) (by rwa [abs_neg]) (by rwa [abs_neg])).2.2]

theorem width_pos {P : Square} {a W H : ℝ} (ha : 0 < a) (f : P.box a ⊆ Rectangle W H) :
    0 < W := by
  obtain ⟨l,r,_⟩ := walls ha f
  linarith only [l,r,mul_le_mul_of_nonneg_left (halflo P.unit) ha.le,ha]

def mark (a p i j : ℝ) : ℝ × ℝ := (a*p*i,a*j)

theorem inside_mark {P : Square} {a p i j : ℝ} (ha : 0 < a) (hp : 0 < p)
    (t : At P.c P.s p (P.x/(a*p)) (P.y/a) i j) :
    mark a p i j ∈ interior (P.box a) := by
  obtain ⟨u,v⟩ := t
  apply inside
  · have w := mul_lt_mul_of_pos_left u ha
    rw [← abs_of_pos ha,← abs_mul] at w
    rw [abs_of_pos ha] at w
    rw [show P.c*(a*p*i-P.x)+P.s*(a*j-P.y) =
      a*(P.c*(p*(i-P.x/(a*p)))+P.s*(j-P.y/a)) by field_simp]
    exact w.trans_eq (by ring)
  · have w := mul_lt_mul_of_pos_left v ha
    rw [← abs_of_pos ha,← abs_mul] at w
    rw [abs_of_pos ha] at w
    rw [show -P.s*(a*p*i-P.x)+P.c*(a*j-P.y) =
      a*(-P.s*(p*(i-P.x/(a*p)))+P.c*(j-P.y/a)) by field_simp]
    exact w.trans_eq (by ring)

end Stagger
