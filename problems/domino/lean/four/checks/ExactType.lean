import D4Final

/-! Restate the square and the rectangle without using the packing predicates. -/
noncomputable section

def fourFit (h : ℝ) : Prop :=
  ∃ (z : Fin 4 → ℝ × ℝ) (t : Fin 4 → ℝ),
    let u := fun (i : Fin 4) (p : ℝ × ℝ) =>
      (p.1 - (z i).1) * Real.cos (t i) + (p.2 - (z i).2) * Real.sin (t i)
    let v := fun (i : Fin 4) (p : ℝ × ℝ) =>
      (-(p.1 - (z i).1)) * Real.sin (t i) + (p.2 - (z i).2) * Real.cos (t i)
    (∀ i, {p | |u i p| ≤ 1/2 ∧ |v i p| ≤ 1/2} ⊆
      {p | 0 ≤ p.1 ∧ p.1 ≤ 2*h ∧ 0 ≤ p.2 ∧ p.2 ≤ h}) ∧
    ∀ i j, i ≠ j → Disjoint
      {p | |u i p| < 1/2 ∧ |v i p| < 1/2} {p | |u j p| < 1/2 ∧ |v j p| < 1/2}

theorem audited_four :
    ∃ v : ℝ, IsGreatest {x : ℝ | 5*x^3 + 8*x^2 - 32*x - 4 = 0} v ∧
      IsLeast {h : ℝ | fourFit h} v ∧
      1930283306714/10^12 < v ∧ v < 1930283306715/10^12 :=
  DominoFour.dn4

#print axioms audited_four
