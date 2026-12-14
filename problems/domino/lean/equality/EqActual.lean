import EqAtCenter
import EqModel

noncomputable section
namespace Domino.Equal
open Tn5 Independent101 Set
variable {ι : Type} [Fintype ι] {f : ι → Tile} {W Z : ℝ} {m : ℕ}

def CenterCondition (f : ι → Tile) (Z : ℝ) (m : ℕ) : Prop :=
  let S := fun i => Independent101.center (f i)
  ∃ j, (∀ i, (S i).y = Z/2 → i=j) ∧ (S j).y=Z/2 ∧
    |Real.cos (f j).angle|=|Real.sin (f j).angle| ∧
    (∃ k : ℕ, 1 ≤ k ∧ k<m ∧ (S j).x=k+gap Z/2) ∧
    flank S j ∧ upperFlank S Z j

/-- This is a statement about the given placement, with the same labels and angles. -/
theorem actual_center (p : Placed 1 W Z f) (n : Fintype.card ι = 2*m+1)
    (hz : 1+Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (width : W = (m:ℝ)+gap Z) : CenterCondition f Z m := by
  obtain ⟨S,F,a⟩ := as_family p
  obtain ⟨j,one,y,c,s,⟨k,hk,hm,x⟩,⟨⟨l,ll,ls⟩,⟨r,rr,rs⟩⟩,⟨⟨u,uu,us⟩,⟨v,vv,vs⟩⟩⟩ :=
    equal_center F n hz zH width
  refine ⟨j, ?_, (a j).y.symm.trans y,return_angle (a j) (F.unit j) c s,
    ⟨k,hk,hm,(a j).x.symm.trans x⟩,
    ⟨⟨l,?_,return_axis (a l) (a j) ls⟩,⟨r,?_,return_axis (a j) (a r) rs⟩⟩,
    ⟨⟨u,?_,return_axis (a u) (a j) us⟩,⟨v,?_,return_axis (a j) (a v) vs⟩⟩⟩
  · exact fun i h => one i ((a i).y.trans h)
  · exact (a l).y.symm.trans_le ll
  · exact (a r).y.symm.trans_le rr
  · exact uu.trans_eq (a u).y
  exact vv.trans_eq (a v).y

theorem nine_center {f : Fin 9 → Tile} (p : Placed 1 (2*H) H f) :
    CenterCondition f H 4 := by
  have lo : 1+Real.sqrt 2 < H := by unfold H;linarith [rtRange.2]
  have hi : H ≤ 5*Real.sqrt 2/2-1 := by unfold H;linarith [rtRange.1]
  exact actual_center p (Fintype.card_fin _) lo hi (by norm_num [gap,H];ring)

omit [Fintype ι] in
theorem actual_dilate {a c : ℝ} (p : Placed a W Z f) (hc : 0 < c) :
    Placed (c*a) (c*W) (c*Z) (Wheel.dilate c ∘ f) := by
  constructor
  · intro i x hx
    rw [Function.comp_apply,Wheel.scale_square hc] at hx
    obtain ⟨q,hq,rfl⟩ := hx
    obtain ⟨x,y,z,t⟩ := p.1 i hq
    change 0 ≤ c*q.1 ∧ c*q.1 ≤ c*W ∧ 0 ≤ c*q.2 ∧ c*q.2 ≤ c*Z
    exact ⟨mul_nonneg hc.le x,mul_le_mul_of_nonneg_left y hc.le,
      mul_nonneg hc.le z,mul_le_mul_of_nonneg_left t hc.le⟩
  intro i j ne
  simp only [Function.comp_apply,Wheel.scale_square hc,←Homeomorph.image_interior]
  exact disjoint_image_of_injective (Homeomorph.smulOfNeZero c hc.ne').injective (p.2 i j ne)

theorem nine_scaled {a : ℝ} (ha : 0 < a) {f : Fin 9 → Tile}
    (p : Placed a (2*(a*H)) (a*H) f) :
    CenterCondition (Wheel.dilate a⁻¹ ∘ f) H 4 := by
  apply nine_center
  have e := actual_dilate p (inv_pos.mpr ha)
  have l : a⁻¹*(2*(a*H))=2*H := by field_simp
  have z : a⁻¹*(a*H)=H := by field_simp
  rwa [l,z,inv_mul_cancel₀ ha.ne'] at e
end Domino.Equal
