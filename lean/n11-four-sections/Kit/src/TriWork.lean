import TriMove

namespace S11.Tri

structure Work where
  len : Nat → Nat
  ok : Nat → Nat → Bool

/-- Every actual slot before the indicated position has passed. -/
def Work.upto (w : Work) (i j : Nat) : Prop :=
  ∀ a b, b < w.len a → a < i ∨ (a = i ∧ b < j) → w.ok a b = true

def Work.done (w : Work) := w.upto 12 0

theorem Work.get {w : Work} {i j : Nat} (h : w.done) (hi : i < 12) (hj : j < w.len i) :
    w.ok i j = true := h _ _ hj (.inl hi)

theorem Work.beginning (w : Work) : w.upto 0 0 := by
  intro a b hb h
  omega

def Work.scan (w : Work) (a b : Nat) : Nat → Nat → Nat → Bool
  | 0,i,j => Nat.beq i a && Nat.beq j b
  | t+1,i,j =>
    if Nat.ble (w.len i) j then w.scan a b t (i+1) 0
    else w.ok i j && w.scan a b t i (j+1)

theorem scanned {w : Work} {i j a b : Nat} (t : Nat)
    (before : w.upto i j) (pass : w.scan a b t i j = true) : w.upto a b := by
  induction t generalizing i j with
  | zero =>
    rw [Work.scan,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at pass
    rw [← pass.1,← pass.2]
    exact before
  | succ t ih =>
    rw [Work.scan] at pass
    split at pass
    · next endRow =>
      rw [Nat.ble_eq] at endRow
      refine ih ?_ pass
      intro k p hp h
      apply before k p hp
      by_cases e : k=i
      · subst k
        exact Or.inr ⟨rfl,by omega⟩
      · exact Or.inl (by omega)
    · rw [Bool.and_eq_true] at pass
      refine ih ?_ pass.2
      intro k p hp h
      by_cases e : k=i ∧ p=j
      · rw [e.1,e.2]
        exact pass.1
      · exact before k p hp (by omega)

end S11.Tri
