import EqActual

/-! Expanded dn9 statement for centers of the given side-a tiles. -/
noncomputable section
namespace Domino.Equal
open Independent101 Set

theorem nine_coordinates {a : ℝ} (ha : 0 < a) (X Y θ : Fin 9 → ℝ)
    (pack :
      let S := fun i : Fin 9 => {p : ℝ × ℝ |
        ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) a ∧
          p = (X i + u*Real.cos (θ i) - v*Real.sin (θ i),
               Y i + u*Real.sin (θ i) + v*Real.cos (θ i))}
      (∀ i, S i ⊆ {p : ℝ × ℝ |
        0 ≤ p.1 ∧ p.1 ≤ 2*(a*(2+Real.sqrt 2/3)) ∧ 0 ≤ p.2 ∧ p.2 ≤ a*(2+Real.sqrt 2/3)}) ∧
      ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) :
    let cx := fun i => X i + a*(Real.cos (θ i)-Real.sin (θ i))/2
    let cy := fun i => Y i + a*(Real.sin (θ i)+Real.cos (θ i))/2
    ∃ j, (∀ i, cy i = a*(2+Real.sqrt 2/3)/2 → i=j) ∧
      cy j = a*(2+Real.sqrt 2/3)/2 ∧ |Real.cos (θ j)|=|Real.sin (θ j)| ∧
      ∃ k : ℕ, 1 ≤ k ∧ k < 4 ∧ cx j = a*(k+Real.sqrt 2/3) := by
  let f : Fin 9 → Tile := fun i => ⟨X i,Y i,θ i⟩
  have h : Placed a (2*(a*H)) (a*H) f := pack
  obtain ⟨j,one,y,tilt,⟨k,lo,hi,x⟩,_⟩ := nine_scaled ha h
  let P := fun i => Independent101.center ((Wheel.dilate a⁻¹ ∘ f) i)
  have ey (i) : a*(P i).y = Y i + a*(Real.sin (θ i)+Real.cos (θ i))/2 := by
    simp only [P,Function.comp_apply,Independent101.center,Wheel.dilate,f]
    rw [mul_add,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    ring
  have ex (i) : a*(P i).x = X i + a*(Real.cos (θ i)-Real.sin (θ i))/2 := by
    simp only [P,Function.comp_apply,Independent101.center,Wheel.dilate,f]
    rw [mul_add,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    ring
  change (P j).y = H/2 at y
  change (P j).x = (k:ℝ)+gap H/2 at x
  dsimp only
  refine ⟨j,?_,?_,tilt,k,lo,hi,?_⟩
  · intro i e
    apply one i
    change (P i).y = H/2
    apply mul_left_cancel₀ ha.ne'
    rw [ey,e,H]
    ring
  · rw [←ey,y,H]
    ring
  rw [←ex,x,gap,H]
  ring
end Domino.Equal
