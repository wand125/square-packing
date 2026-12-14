import EqClass

open Set
noncomputable section

-- Literal closed sets, with all angles, offsets, surface contacts and label permutations explicit.
def pieceAt (s X Y θ : ℝ) : Set (ℝ × ℝ) := {P |
  ∃ x y : ℝ, (0 ≤ x ∧ x ≤ s) ∧ (0 ≤ y ∧ y ≤ s) ∧
    P = (X + x * Real.cos θ - y * Real.sin θ,
         Y + x * Real.sin θ + y * Real.cos θ)}

def validAt {n : ℕ} (s w h : ℝ) (X Y θ : Fin n → ℝ) : Prop :=
  let A := fun i => pieceAt s (X i) (Y i) (θ i)
  (∀ i, A i ⊆ {P | 0 ≤ P.1 ∧ P.1 ≤ w ∧ 0 ≤ P.2 ∧ P.2 ≤ h}) ∧
    ∀ i j, i ≠ j → Disjoint (interior (A i)) (interior (A j))

def explicitShape {m : ℕ} (s z : ℝ) (k : ℕ) (a b : Fin m → ℝ) :
    (Fin m × Bool) ⊕ Unit → Set (ℝ × ℝ) :=
  let g := 2 + Real.sqrt 2 - z
  Sum.elim (fun t =>
    pieceAt s (s*((t.1.val : ℝ) + if t.1.val < k then 0 else g))
      (s*(if t.2 then z-1-b t.1 else a t.1)) 0)
    (fun _ => pieceAt s (s*(k+g/2)) (s*(z/2-Real.sqrt 2/2)) (Real.pi/4))

theorem audited_shapes {s z : ℝ} {m : ℕ} (hs : 0 < s) (l : 1+Real.sqrt 2 < z)
    (h : z ≤ 5*Real.sqrt 2/2-1) (X Y θ : Fin (2*m+1) → ℝ) :
    validAt s (s*((m:ℝ)+(2+Real.sqrt 2-z))) (s*z) X Y θ ↔
      ∃ (k : ℕ) (a b : Fin m → ℝ) (e : ((Fin m × Bool) ⊕ Unit) ≃ Fin (2*m+1)),
        (1 ≤ k ∧ k < m) ∧
        (∀ r, 0 ≤ a r ∧ 0 ≤ b r ∧ a r + b r ≤ z-2) ∧
        (∀ r : Fin m, r.val+1=k ∨ r.val=k → a r=0 ∧ b r=0) ∧
        ∀ i, pieceAt s (X (e i)) (Y (e i)) (θ (e i)) = explicitShape s z k a b i := by
  let f : Fin (2*m+1) → Independent101.Tile := fun i => ⟨X i,Y i,θ i⟩
  change Domino.Placed s (s*(m+Domino.Equal.gap z)) (s*z) f ↔ _
  rw [Domino.Equal.classification_iff (m:=m) (Fintype.card_fin _) hs l h]
  constructor
  · rintro ⟨k,a,b,e,q,same⟩
    refine ⟨k,a,b,e,⟨q.left,q.right⟩,fun r => ⟨q.low r,q.high r,q.pair r⟩,q.near,?_⟩
    rintro (t|t)
    · exact same (.inl t)
    exact same (.inr t)
  rintro ⟨k,a,b,e,⟨lo,hi⟩,v,w,same⟩
  refine ⟨k,a,b,e,⟨lo,hi,fun r => (v r).1,fun r => (v r).2.1,fun r => (v r).2.2,w⟩,?_⟩
  rintro (t|t)
  · exact same (.inl t)
  exact same (.inr t)

theorem audited_nine_shapes {s : ℝ} (hs : 0 < s) (X Y θ : Fin 9 → ℝ) :
    validAt s (2*(s*(2+Real.sqrt 2/3))) (s*(2+Real.sqrt 2/3)) X Y θ ↔
      ∃ (k : ℕ) (a b : Fin 4 → ℝ) (e : ((Fin 4 × Bool) ⊕ Unit) ≃ Fin 9),
        (k=1 ∨ k=2 ∨ k=3) ∧
        (∀ r, 0 ≤ a r ∧ 0 ≤ b r ∧ a r + b r ≤ Real.sqrt 2/3) ∧
        (∀ r : Fin 4, r.val+1=k ∨ r.val=k → a r=0 ∧ b r=0) ∧
        ∀ i, pieceAt s (X (e i)) (Y (e i)) (θ (e i)) =
          explicitShape s (2+Real.sqrt 2/3) k a b i := by
  let f : Fin 9 → Independent101.Tile := fun i => ⟨X i,Y i,θ i⟩
  change Domino.Placed s (2*(s*Domino.H)) (s*Domino.H) f ↔ _
  rw [Domino.Equal.nine_iff hs f]
  constructor <;> rintro ⟨k,a,b,e,p,q,w,same⟩ <;> refine ⟨k,a,b,e,p,q,w,?_⟩ <;>
    rintro (t|t)
  · exact same (.inl t)
  · exact same (.inr t)
  · exact same (.inl t)
  exact same (.inr t)

#print axioms audited_shapes
#print axioms audited_nine_shapes
