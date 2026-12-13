import GridCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp

/-! The geometric statement uses arbitrary real centers and arbitrary unit
directions. Closed squares may touch. Only the topological interiors are
required to be disjoint. -/
noncomputable section
namespace EquiGrid

structure Square where
  x : ℝ
  y : ℝ
  c : ℝ
  s : ℝ
  unit : c^2+s^2=1

def rotate (x y θ : ℝ) : Square :=
  ⟨x,y,Real.cos θ,Real.sin θ,Real.cos_sq_add_sin_sq θ⟩

def Triangle (L : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2/2 ≤ q*p.1 ∧ q*p.1+p.2/2 ≤ q*L}

def Square.box (P : Square) (a : ℝ) : Set (ℝ × ℝ) :=
  {p | |P.c*(p.1-P.x)+P.s*(p.2-P.y)| ≤ a/2 ∧
       |-P.s*(p.1-P.x)+P.c*(p.2-P.y)| ≤ a/2}

def Packing {ι : Type} (a L : ℝ) (S : ι → Square) : Prop :=
  (∀ i, (S i).box a ⊆ Triangle L) ∧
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
    a*half u v ≤ w := by
  have h : |a/2| ≤ a/2 := le_of_eq (abs_of_pos (by positivity))
  have g : |-(a/2)| ≤ a/2 := by rw [abs_neg]; exact h
  unfold half
  rcases le_total 0 u with s|s <;> rcases le_total 0 v with t|t
  · rw [abs_of_nonneg s,abs_of_nonneg t]
    linarith only [f _ _ g g]
  · rw [abs_of_nonneg s,abs_of_nonpos t]
    linarith only [f _ _ g h]
  · rw [abs_of_nonpos s,abs_of_nonneg t]
    linarith only [f _ _ h g]
  · rw [abs_of_nonpos s,abs_of_nonpos t]
    linarith only [f _ _ h h]

def Square.B (P : Square) := P.c/2+q*P.s
def Square.D (P : Square) := q*P.c-P.s/2

theorem Square.frame (P : Square) : Frame P.c P.B (-P.s) P.D := by
  unfold B D
  have r := P.unit
  constructor
  · unfold Dir
    linear_combination (3/4)*r + (P.s^2-1)*qq
  · unfold Dir
    linear_combination (3/4)*r + (P.c^2-1)*qq
  · linarith
  · linear_combination r + (P.c^2+P.s^2)*qq
  · linear_combination r + (P.c^2+P.s^2)*qq

theorem walls {P : Square} {a L : ℝ} (ha : 0 < a) (f : P.box a ⊆ Triangle L) :
    a*half P.B P.D ≤ q*P.x-P.y/2 ∧ a*half P.c (-P.s) ≤ P.y ∧
    a*half (P.B-P.c) (P.D- -P.s) ≤ q*L-q*P.x-P.y/2 := by
  have h (x y : ℝ) (u : |x| ≤ a/2) (v : |y| ≤ a/2) :=
    f (corner_in P u v)
  simp only [Triangle,Set.mem_setOf_eq] at h
  unfold Square.B Square.D
  refine ⟨support ha ?_,support ha ?_,support ha ?_⟩
  · intro x y i j
    linarith only [(h y (-x) j (by rwa [abs_neg])).2.1]
  · intro x y i j
    linarith only [(h (-y) x (by rwa [abs_neg]) i).1]
  · intro x y i j
    linarith only [(h (-y) x (by rwa [abs_neg]) i).2.2]

end EquiGrid
