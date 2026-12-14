import MeshCount
import MeshUpper

/-! Sharp width certificates and the domino applications, with no restriction
on the orientation of the individual squares. -/
noncomputable section
namespace Stagger
variable {m k n : ℕ} {a H : ℝ}

theorem width_least (m2 : 2 ≤ m) (ha : 0 < a)
    (z0 : a*((k:ℝ)+1) ≤ H) (z1 : H ≤ a*(2*d+k*q))
    (many : capacity m k < n) (few : n ≤ m*(k+1)) :
    IsLeast {W : ℝ | ∃ S : Fin n → Square, Packing a W H S} (a*m) := by
  constructor
  · exact grid_upper (m:=m) (k:=k+1) ha le_rfl (by simpa only [Nat.cast_add,Nat.cast_one]) few
  · rintro W ⟨S,pack⟩
    by_contra! small
    have le := grid_bound m2 ha small z1 S pack
    rw [Fintype.card_fin] at le
    exact (not_lt_of_ge le) many

def DominoSides (a : ℝ) (n : ℕ) : Set ℝ :=
  {L : ℝ | ∃ S : Fin n → Square, Packing a (2*L) L S}

theorem domino_least (m2 : 2 ≤ m) (ha : 0 < a)
    (z0 : (k:ℝ)+1 ≤ (m:ℝ)/2) (z1 : (m:ℝ)/2 ≤ 2*d+k*q)
    (many : capacity m k < n) (few : n ≤ m*(k+1)) :
    IsLeast (DominoSides a n) (a*m/2) := by
  constructor
  · apply grid_upper (m:=m) (k:=k+1) ha _ _ few
    · linarith only
    · rw [Nat.cast_add,Nat.cast_one]
      linarith only [mul_le_mul_of_nonneg_left z0 ha.le]
  · rintro L ⟨S,pack⟩
    by_contra! small
    have w : 2*L < a*m := by linarith only [small]
    have z : L ≤ a*(2*d+k*q) := by
      linarith only [small,mul_le_mul_of_nonneg_left z1 ha.le]
    have le := grid_bound m2 ha w z S pack
    rw [Fintype.card_fin] at le
    exact (not_lt_of_ge le) many

theorem height_lower (k : ℕ) :
    2*(457/500) + k*(433/500) ≤ 2*d+k*q := by
  have ld : 457/500 < d := by
    unfold d
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have lq : 433/500 < q := by nlinarith [qpos,qsq]
  linarith only [ld,mul_le_mul_of_nonneg_left lq.le (Nat.cast_nonneg (α:=ℝ) k)]

theorem domino_cert (m2 : 2 ≤ m) (ha : 0 < a)
    (lo : 2*(k+1) ≤ m) (hi : 250*m ≤ 914+433*k)
    (many : capacity m k < n) (few : n ≤ m*(k+1)) :
    IsLeast (DominoSides a n) (a*m/2) := by
  apply domino_least m2 ha _ _ many few
  · have t : 2*((k:ℝ)+1) ≤ m := by exact_mod_cast lo
    linarith
  · have t : 250*(m:ℝ) ≤ 914+433*k := by exact_mod_cast hi
    linarith only [t,height_lower k]

theorem dn10 (ha : 0 < a) : IsLeast (DominoSides a 10) (a*5/2) := by
  simpa only [Nat.cast_ofNat] using
    domino_cert (n:=10) (m:=5) (k:=1) (by decide) ha (by decide) (by decide) (by decide) (by decide)

theorem dn20 (ha : 0 < a) : IsLeast (DominoSides a 20) (a*7/2) := by
  simpa only [Nat.cast_ofNat] using
    domino_cert (n:=20) (m:=7) (k:=2) (by decide) ha (by decide) (by decide) (by decide) (by decide)

theorem dn21 (ha : 0 < a) : IsLeast (DominoSides a 21) (a*7/2) := by
  simpa only [Nat.cast_ofNat] using
    domino_cert (n:=21) (m:=7) (k:=2) (by decide) ha (by decide) (by decide) (by decide) (by decide)

theorem dn_range (ha : 0 < a) {m n : ℕ}
    (t : m=3 ∧ n=3 ∨ m=4 ∧ n=8 ∨ m=5 ∧ n=10 ∨ m=6 ∧ 17 ≤ n ∧ n ≤ 18 ∨
         m=7 ∧ 20 ≤ n ∧ n ≤ 21 ∨ m=8 ∧ 31 ≤ n ∧ n ≤ 32 ∨
         m=10 ∧ 48 ≤ n ∧ n ≤ 50 ∨ m=12 ∧ 70 ≤ n ∧ n ≤ 72 ∨
         m=14 ∧ 95 ≤ n ∧ n ≤ 98) : IsLeast (DominoSides a n) (a*m/2) := by
  apply domino_cert (k:=m/2-1) (by omega) ha
  all_goals
    rcases t with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;>
      norm_num [capacity] <;> omega

end Stagger
