import MeshSmall
import MeshSwap

/-! A single theorem collects every domino instance obtained by this method.
The two parameters are the number of tiles and twice the target short side. -/
noncomputable section
namespace Stagger

def Cases (n m : ℕ) : Prop :=
  (m=2 ∧ 1 ≤ n ∧ n ≤ 2) ∨ (m=3 ∧ n=3) ∨ (m=4 ∧ 5 ≤ n ∧ n ≤ 8) ∨
  (m=5 ∧ n=10) ∨ (m=6 ∧ 16 ≤ n ∧ n ≤ 18) ∨ (m=7 ∧ 20 ≤ n ∧ n ≤ 21) ∨
  (m=8 ∧ 31 ≤ n ∧ n ≤ 32) ∨ (m=10 ∧ 48 ≤ n ∧ n ≤ 50) ∨
  (m=12 ∧ 70 ≤ n ∧ n ≤ 72) ∨ (m=14 ∧ 95 ≤ n ∧ n ≤ 98)

theorem all_cases {a : ℝ} {n m : ℕ} (ha : 0 < a) (t : Cases n m) :
    IsLeast {L : ℝ | ∃ S : Fin n → Square, Packing a (2*L) L S} (a*m/2) := by
  rcases t with ⟨rfl,p,b⟩|t|⟨rfl,p,b⟩|t|⟨rfl,p,b⟩|t
  · rw [show a*(2:ℕ)/2 = a by push_cast; ring]
    exact dn1_to_2 ha p b
  · exact dn_range ha (Or.inl t)
  · rw [show a*(4:ℕ)/2 = 2*a by push_cast; ring]
    exact dn5_to_8 ha p b
  · exact dn_range ha (Or.inr (Or.inr (Or.inl t)))
  · rcases eq_or_lt_of_le p with rfl|l
    · rw [show a*(6:ℕ)/2 = 3*a by push_cast; ring]
      exact dn16 ha
    · exact dn_range ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,l,b⟩))))
  · exact dn_range ha (Or.inr (Or.inr (Or.inr (Or.inr t))))

end Stagger
