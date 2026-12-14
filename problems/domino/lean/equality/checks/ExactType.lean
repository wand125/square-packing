import DomAll

open Set
noncomputable section

-- An independent spelling of the packing model, using only mathlib names.
def squares (N : ℕ) (s w h : ℝ) : Prop :=
  ∃ X Y θ : Fin N → ℝ,
    let piece (j : Fin N) : Set (ℝ × ℝ) := {P |
      ∃ x y : ℝ, (0 ≤ x ∧ x ≤ s) ∧ (0 ≤ y ∧ y ≤ s) ∧
        P = (X j + x * Real.cos (θ j) - y * Real.sin (θ j),
             Y j + x * Real.sin (θ j) + y * Real.cos (θ j))}
    (∀ j, piece j ⊆ {P | 0 ≤ P.1 ∧ P.1 ≤ w ∧ 0 ≤ P.2 ∧ P.2 ≤ h}) ∧
    (∀ i j, i ≠ j → Disjoint (interior (piece i)) (interior (piece j)))

variable {s h : ℝ} {k : ℕ}
theorem audited_nine (hs : 0 < s) :
    IsLeast {x : ℝ | squares 9 s (2*x) x} (s * (2 + Real.sqrt 2/3)) :=
  Domino.free_minimum hs

theorem audited_ten (hs : 0 < s) :
    IsLeast {x : ℝ | squares 10 s (2*x) x} (s * (5/2)) :=
  Domino.ten_free_minimum hs

theorem audited_width (hk : 2 ≤ k) (hs : 0 < s) (a : s*(1+Real.sqrt 2) ≤ h)
    (b : h ≤ s*(5*Real.sqrt 2/2-1)) :
    IsLeast {w : ℝ | squares (2*k+1) s w h} (s*(k+2+Real.sqrt 2)-h) :=
  Domino.width_minimum hk hs a b

theorem audited_even (hk : 1 ≤ k) (hs : 0 < s) (a : 2*s ≤ h)
    (b : h ≤ s*(5*Real.sqrt 2/2-1)) :
    IsLeast {w : ℝ | squares (2*k) s w h} (s*k) :=
  Domino.even_minimum hk hs a b

theorem audited_odd (hk : 2 ≤ k) (hs : 0 < s) (a : 2*s ≤ h)
    (b : h ≤ s*(5*Real.sqrt 2/2-1)) :
    IsLeast {w : ℝ | squares (2*k+1) s w h} (min (s*(k+1)) (s*(k+2+Real.sqrt 2)-h)) :=
  Domino.odd_minimum hk hs a b

#print axioms audited_nine
#print axioms audited_ten
#print axioms audited_width
#print axioms audited_even
#print axioms audited_odd


theorem audited_all {n : ℕ} (hn : 1 ≤ n) (hs : 0 < s) (a : 2*s ≤ h)
    (b : h ≤ s*(5*Real.sqrt 2/2-1)) :
    IsLeast {w : ℝ | squares n s w h}
      (let j : ℝ := (n/2 : ℕ)
       if n = 1 then s else if n = 3 then 2*s
       else if n%2 = 0 then s*j
       else min (s*(j+1)) (s*(j+2+Real.sqrt 2)-h)) :=
  Domino.all_minimum hn hs a b

#print axioms audited_all
