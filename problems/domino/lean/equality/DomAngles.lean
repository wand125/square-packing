import Tn5.Interior
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace Independent101

structure Tile where
  x : ℝ
  y : ℝ
  angle : ℝ

def tile (t : Tile) : Set (ℝ × ℝ) :=
  {p | ∃ u v : ℝ, u ∈ Set.Icc (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧
    p = (t.x + u*Real.cos t.angle - v*Real.sin t.angle,
         t.y + u*Real.sin t.angle + v*Real.cos t.angle)}

def center (t : Tile) : Tn5.Sq :=
  ⟨t.x+(Real.cos t.angle-Real.sin t.angle)/2,
   t.y+(Real.sin t.angle+Real.cos t.angle)/2,Real.cos t.angle, Real.sin t.angle⟩

theorem unit_center (t : Tile) : (center t).c^2 + (center t).s^2 = 1 :=
  Real.cos_sq_add_sin_sq t.angle

theorem tile_eq (t : Tile) : tile t = Tn5.Square (center t) := by
  ext p
  constructor
  · rintro ⟨u,v,⟨a,b⟩,⟨c,d⟩,rfl⟩
    refine ⟨u-1/2,v-1/2,abs_le.mpr ⟨by linarith,by linarith⟩,
      abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    apply Prod.ext <;> dsimp [center] <;> ring
  rintro ⟨u,v,hu,hv,rfl⟩
  obtain ⟨a,b⟩ := abs_le.mp hu
  obtain ⟨c,d⟩ := abs_le.mp hv
  refine ⟨u+1/2,v+1/2,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
  apply Prod.ext <;> dsimp [center] <;> ring

end Independent101

namespace Wheel
open Set Independent101

def point (t : Tile) (u v : ℝ) : ℝ × ℝ :=
  (t.x + u * Real.cos t.angle - v * Real.sin t.angle,
   t.y + u * Real.sin t.angle + v * Real.cos t.angle)

def square (a : ℝ) (t : Tile) : Set (ℝ × ℝ) :=
  {p | ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧ p = point t u v}

theorem unit_square (t : Tile) : square 1 t = tile t := rfl

/-- Strict inequalities follow from topological interior, including at arbitrary angles. -/
theorem open_point {t : Tile} {p : ℝ × ℝ} (hp : p ∈ interior (square 1 t)) :
    ∃ u v : ℝ, u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 ∧ p = point t u v := by
  obtain ⟨u,v,_,_,rfl⟩ := interior_subset hp
  rw [unit_square, tile_eq, Tn5.mem_interior (unit_center t)] at hp
  obtain ⟨hu,hv⟩ := hp
  simp only [Independent101.center,point] at hu hv
  have eu := Real.cos_sq_add_sin_sq t.angle
  have x : Real.cos t.angle * (t.x + u * Real.cos t.angle - v * Real.sin t.angle -
             (t.x + (Real.cos t.angle - Real.sin t.angle) / 2)) +
           Real.sin t.angle * (t.y + u * Real.sin t.angle + v * Real.cos t.angle -
             (t.y + (Real.sin t.angle + Real.cos t.angle) / 2)) = u - 1/2 := by
    linear_combination (u-1/2) * eu
  have y : Real.cos t.angle * (t.y + u * Real.sin t.angle + v * Real.cos t.angle -
             (t.y + (Real.sin t.angle + Real.cos t.angle) / 2)) -
           Real.sin t.angle * (t.x + u * Real.cos t.angle - v * Real.sin t.angle -
             (t.x + (Real.cos t.angle - Real.sin t.angle) / 2)) = v - 1/2 := by
    linear_combination (v-1/2) * eu
  rw [x,abs_lt] at hu
  rw [y,abs_lt] at hv
  exact ⟨u,v,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,rfl⟩

variable {a c : ℝ}

def dilate (c : ℝ) (t : Tile) : Tile := ⟨c*t.x,c*t.y,t.angle⟩

theorem scale_square (hc : 0 < c) (t : Tile) :
    square (c*a) (dilate c t) = (Homeomorph.smulOfNeZero c hc.ne') '' square a t := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.smulOfNeZero c hc.ne'
  have eq (u v : ℝ) : e (point t u v) = point (dilate c t) (c*u) (c*v) := by
    change c • point t u v = _
    apply Prod.ext <;> simp only [point,dilate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have divide {u : ℝ} (h : u ∈ Icc (0:ℝ) (c*a)) : u/c ∈ Icc (0:ℝ) a :=
    ⟨div_nonneg h.1 hc.le,(div_le_iff₀ hc).mpr ((mul_comm c a) ▸ h.2)⟩
  have times {u : ℝ} (h : u ∈ Icc (0:ℝ) a) : c*u ∈ Icc (0:ℝ) (c*a) :=
    ⟨mul_nonneg hc.le h.1,mul_le_mul_of_nonneg_left h.2 hc.le⟩
  ext p
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    refine ⟨_,⟨u/c,v/c,divide hu,divide hv,rfl⟩,?_⟩
    simpa only [mul_div_cancel₀ _ hc.ne'] using eq (u/c) (v/c)
  rintro ⟨_,⟨u,v,hu,hv,rfl⟩,rfl⟩
  exact ⟨c*u,c*v,times hu,times hv,eq u v⟩

end Wheel
