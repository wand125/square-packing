import Tn5Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace Domino
open Tn5
structure Family {ι : Type} (W Z : ℝ) (S : ι → Sq) : Prop where
  unit : ∀ i, (S i).Unit
  inside : ∀ i, (S i).h ≤ (S i).x ∧ (S i).x + (S i).h ≤ W ∧
    (S i).h ≤ (S i).y ∧ (S i).y + (S i).h ≤ Z
  sep : ∀ i j, i ≠ j → Sep (S i) (S j)

end Domino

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

/-! Any real angle is admitted. Positive dilation transports topological
interiors and containment together, including at touching boundaries. -/
namespace Domino
open Set Tn5 Independent101
variable {ι : Type} {a c W Z : ℝ} {n : ℕ}
def Box (W Z : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ Z}

def Placed (a W Z : ℝ) (f : ι → Tile) : Prop :=
  (∀ i, Wheel.square a (f i) ⊆ Box W Z) ∧
    ∀ i j, i ≠ j → Disjoint (interior (Wheel.square a (f i))) (interior (Wheel.square a (f j)))

def Fits (n : ℕ) (a W Z : ℝ) : Prop := ∃ f : Fin n → Tile, Placed a W Z f

theorem Fits.larger {W' Z' : ℝ} (h : Fits n a W Z) (w : W ≤ W') (z : Z ≤ Z') :
    Fits n a W' Z' := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_,hf.2⟩
  intro i p hp
  obtain ⟨a,b,c,d⟩ := hf.1 i hp
  exact ⟨a,b.trans w,c,d.trans z⟩

theorem Placed.dilate {f : ι → Tile} (hf : Placed a W Z f) (hc : 0 < c) :
    Placed (c*a) (c*W) (c*Z) (Wheel.dilate c ∘ f) := by
  constructor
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

theorem Fits.dilation (h : Fits n a W Z) (hc : 0 < c) : Fits n (c*a) (c*W) (c*Z) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨_, Placed.dilate hf hc⟩

theorem normalize (ha : 0 < a) : Fits n a W Z ↔ Fits n 1 (W/a) (Z/a) := by
  constructor
  · intro h
    simpa only [inv_mul_cancel₀ ha.ne',←div_eq_inv_mul] using h.dilation (inv_pos.mpr ha)
  intro h
  simpa only [mul_one,mul_div_cancel₀ _ ha.ne'] using h.dilation ha

theorem Placed.represent {f : Fin n → Tile} (h : Placed 1 W Z f) :
    ∃ S : Fin n → Sq, Family W Z S ∧ ∀ i, Wheel.square 1 (f i) = Square (S i) := by
  choose g hg using fun i => (Independent101.center (f i)).normalize (unit_center (f i))
  have u (i) := (hg i).2
  have eq (i) : Wheel.square 1 (f i) = Square (g i) := by
    rw [Wheel.unit_square,tile_eq]
    ext p
    rw [mem_square (unit_center (f i)),mem_square (u i).1]
    exact ((hg i).1.has _ _).symm
  refine ⟨g,⟨u,?_,?_⟩,eq⟩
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

theorem unit_model (h : Fits n 1 W Z) : ∃ S : Fin n → Sq, Family W Z S := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨S,u,_⟩ := Placed.represent hf
  exact ⟨S,u⟩

end Domino

/-! The converse to unit_model, including touching unit squares. -/
namespace Domino.Steps
open Tn5 Set Independent101
variable {n : ℕ} {W Z : ℝ} {A : Sq} {x y : ℝ}

def Enclosed (W Z : ℝ) (A : Sq) :=
  A.h ≤ A.x ∧ A.x+A.h ≤ W ∧ A.h ≤ A.y ∧ A.y+A.h ≤ Z

theorem has_box (ha : A.Unit) (e : Enclosed W Z A) (p : A.Has x y) :
    (x,y) ∈ Box W Z := by
  have a := p.bound ha 1 0
  have b := p.bound ha (-1) (-0)
  have c := p.bound ha 0 1
  have d := p.bound ha (-0) (-1)
  rw [Sq.w_neg] at b d
  rw [ha.w1] at a b
  rw [ha.w2] at c d
  obtain ⟨l,r,u,v⟩ := e
  change 0≤x ∧ x≤W ∧ 0≤y ∧ y≤Z
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem choose_tile (ha : A.Unit) : ∃ t : Tile, Wheel.square 1 t = Square A := by
  let θ := Real.arcsin A.s
  have s : Real.sin θ=A.s := Real.sin_arcsin
    (by linarith [neg_le_abs A.s,ha.2,ha.c_le]) (by linarith [le_abs_self A.s,ha.2,ha.c_le])
  have c : Real.cos θ=A.c := by
    unfold θ
    rw [Real.cos_arcsin,show 1-A.s^2=A.c^2 by linarith [ha.1],Real.sqrt_sq ha.c_nonneg]
  let t : Tile := ⟨A.x-(A.c-A.s)/2,A.y-(A.s+A.c)/2,θ⟩
  have g : Independent101.center t = A := by
    simp [Independent101.center,t,s,c]
  exact ⟨t,by rw [Wheel.unit_square,tile_eq,g]⟩

theorem place {S : Fin n → Sq} (f : Family W Z S) :
    ∃ t : Fin n → Tile, Placed 1 W Z t ∧ ∀ i, Wheel.square 1 (t i) = Square (S i) := by
  choose t eq using (fun i => choose_tile (f.unit i))
  refine ⟨t,⟨?_,?_⟩,eq⟩
  · intro i p hp
    rw [eq] at hp
    exact has_box (f.unit i) (f.inside i) ((mem_square (f.unit i).1 p).mp hp)
  intro i k ne
  rw [eq,eq]
  exact disjoint_of_axis (f.unit i) (f.unit k) (f.sep i k ne)

theorem family_fits {S : Fin n → Sq} (f : Family W Z S) : Fits n 1 W Z := by
  obtain ⟨t,u,_⟩ := place f
  exact ⟨t,u⟩

end Domino.Steps
