import MeshSummary

/-! Check the box, the closed squares, the grid bound and all 25 instances.
A Stagger.Square stores a center and a unit direction. -/
noncomputable section

def fitsMesh {ι : Type} (a w h : ℝ) (f : ι → Stagger.Square) : Prop :=
  let tile := fun (i : ι) => {p : ℝ × ℝ |
    |(f i).c*(p.1-(f i).x) + (f i).s*(p.2-(f i).y)| ≤ a/2 ∧
    |-(f i).s*(p.1-(f i).x) + (f i).c*(p.2-(f i).y)| ≤ a/2}
  (∀ i, tile i ⊆ Set.Icc 0 w ×ˢ Set.Icc 0 h) ∧
    ∀ i j, i ≠ j → Disjoint (interior (tile i)) (interior (tile j))

theorem audited_grid {ι : Type} [Fintype ι] {m k : ℕ} {a w h : ℝ}
    (hm : 2 ≤ m) (ha : 0 < a) (hw : w < a*m)
    (hh : h ≤ a*(2*(Real.sqrt 2-1/2)+k*(Real.sqrt 3/2)))
    (f : ι → Stagger.Square) (p : fitsMesh a w h f) :
    Fintype.card ι ≤ ((k+2)/2)*(m-1) + ((k+1)/2)*m :=
  Stagger.grid_bound hm ha hw hh f p

theorem audited_cases {a : ℝ} {n m : ℕ} (ha : 0 < a)
    (c : (m=2 ∧ 1 ≤ n ∧ n ≤ 2) ∨ (m=3 ∧ n=3) ∨
      (m=4 ∧ 5 ≤ n ∧ n ≤ 8) ∨ (m=5 ∧ n=10) ∨
      (m=6 ∧ 16 ≤ n ∧ n ≤ 18) ∨ (m=7 ∧ 20 ≤ n ∧ n ≤ 21) ∨
      (m=8 ∧ 31 ≤ n ∧ n ≤ 32) ∨ (m=10 ∧ 48 ≤ n ∧ n ≤ 50) ∨
      (m=12 ∧ 70 ≤ n ∧ n ≤ 72) ∨ (m=14 ∧ 95 ≤ n ∧ n ≤ 98)) :
    IsLeast {h : ℝ | ∃ f : Fin n → Stagger.Square, fitsMesh a (2*h) h f} (a*m/2) :=
  Stagger.all_cases ha c

#print axioms audited_grid
#print axioms audited_cases
