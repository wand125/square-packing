import DomFamily
import DomAngles

/-! Any real angle is admitted. Positive dilation transports topological
interiors and containment together, including at touching boundaries. -/
noncomputable section
namespace Domino
open Set Tn5 Independent101
variable {ι : Type} {a c W Z : ℝ} {n : ℕ}
def Box (W Z : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}

def Placed (a W Z : ℝ) (f : ι → Tile) : Prop :=
  (∀ i, Wheel.square a (f i) ⊆ Box W Z) ∧
    ∀ i j, i ≠ j → Disjoint (interior (Wheel.square a (f i))) (interior (Wheel.square a (f j)))

def Fits (n : ℕ) (a W Z : ℝ) : Prop := ∃ f : Fin n → Tile, Placed a W Z f

theorem coordinates (n : ℕ) (a W Z : ℝ) :
    Fits n a W Z ↔
    ∃ x y θ : Fin n → ℝ,
      let S := fun i : Fin n => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (x i + u*Real.cos (θ i) - v*Real.sin (θ i),
               y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j)) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun i => (f i).x,fun i => (f i).y,fun i => (f i).angle,h⟩
  rintro ⟨x,y,θ,h⟩
  exact ⟨fun i => ⟨x i,y i,θ i⟩,h⟩

theorem Fits.larger {W' Z' : ℝ} (h : Fits n a W Z) (w : W ≤ W') (z : Z ≤ Z') :
    Fits n a W' Z' := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_,hf.2⟩
  intro i p hp
  obtain ⟨a,b,c,d⟩ := hf.1 i hp
  exact ⟨a,b.trans w,c,d.trans z⟩

theorem Fits.dilation (h : Fits n a W Z) (hc : 0 < c) : Fits n (c*a) (c*W) (c*Z) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨Wheel.dilate c ∘ f,?_,?_⟩
  · intro i p hp
    rw [Function.comp_apply,Wheel.scale_square hc] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    obtain ⟨x,y,z,t⟩ := hf.1 i hq
    change 0 ≤ c*q.1 ∧ c*q.1 ≤ c*W ∧ 0 ≤ c*q.2 ∧ c*q.2 ≤ c*Z
    exact ⟨mul_nonneg hc.le x,mul_le_mul_of_nonneg_left y hc.le,
      mul_nonneg hc.le z,mul_le_mul_of_nonneg_left t hc.le⟩
  intro i j ne
  simp only [Function.comp_apply,Wheel.scale_square hc,←Homeomorph.image_interior]
  exact disjoint_image_of_injective (Homeomorph.smulOfNeZero c hc.ne').injective (hf.2 i j ne)

theorem normalize (ha : 0 < a) : Fits n a W Z ↔ Fits n 1 (W/a) (Z/a) := by
  constructor
  · intro h
    simpa only [inv_mul_cancel₀ ha.ne',←div_eq_inv_mul] using h.dilation (inv_pos.mpr ha)
  intro h
  simpa only [mul_one,mul_div_cancel₀ _ ha.ne'] using h.dilation ha

theorem unit_model (h : Fits n 1 W Z) : ∃ S : Fin n → Sq, Family W Z S := by
  obtain ⟨f,h⟩ := h
  choose g hg using fun i => (Independent101.center (f i)).normalize (unit_center (f i))
  have u (i) := (hg i).2
  have eq (i) : Wheel.square 1 (f i) = Square (g i) := by
    rw [Wheel.unit_square,tile_eq]
    ext p
    rw [mem_square (unit_center (f i)),mem_square (u i).1]
    exact ((hg i).1.has _ _).symm
  refine ⟨g,u,?_,?_⟩
  · intro i
    have hb : ∀ x y, (g i).Has x y → (x,y) ∈ Box W Z := by
      intro x y ha
      apply h.1 i
      rw [eq]
      exact (mem_square (u i).1 (x,y)).mpr ha
    obtain ⟨l,x,hl,el⟩ := support_min (u i) 1 0
    obtain ⟨r,y,hr,er⟩ := support_min (u i) (-1) (-0)
    obtain ⟨w,b,hw,eb⟩ := support_min (u i) 0 1
    obtain ⟨s,t,hs,et⟩ := support_min (u i) (-0) (-1)
    rw [(u i).w1] at el
    rw [Sq.w_neg,(u i).w1] at er
    rw [(u i).w2] at eb
    rw [Sq.w_neg,(u i).w2] at et
    have ll : 0 ≤ l := (hb _ _ hl).1
    have rr : r ≤ W := (hb _ _ hr).2.1
    have bb : 0 ≤ b := (hb _ _ hw).2.2.1
    have tt : t ≤ Z := (hb _ _ hs).2.2.2
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  intro i j ne
  apply axis_of_disjoint (u i) (u j)
  rw [←eq,←eq]
  exact h.2 i j ne

end Domino
