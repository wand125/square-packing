import TriDigit

namespace S11.Tri
theorem radix_pos : 0 < radix := by decide
theorem step_pow (i : Nat) : 2^(25*i) = radix^i := by
  rw [Nat.pow_mul]
  rfl

theorem digit_eq (v i : Nat) : digit v i = v / radix^i % radix := by
  unfold digit lowBit
  rw [Nat.shiftRight_eq_div_pow, step_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 25

theorem digit_bit (v i : Nat) :
    v.testBit (signBit i) = decide (16777216 ≤ digit v i) := by
  unfold signBit lowBit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, step_pow, ← Nat.div_div_eq_div_mul,
      digit_eq]
  change decide (v / radix^i / 16777216 % 2 = 1) = decide (16777216 ≤ v / radix^i % 33554432)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem ones_count (m : Nat) : 33554431 * ones m + 1 = radix^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : ones (m+1) = (radix^(m+1)-1)/33554431 := by
      unfold ones
      rw [Nat.shiftLeft_eq, Nat.one_mul, step_pow]
    rw [he, Nat.pow_succ]
    unfold radix at ih ⊢
    omega

theorem ones_succ (m : Nat) : ones (m+1) = 1 + radix * ones m := by
  have h := ones_count (m+1)
  have g := ones_count m
  rw [Nat.pow_succ] at h
  unfold radix at g h ⊢
  omega

theorem ones_digit {m i t : Nat} (hi : i < m) (ht : t < radix) :
    digit (ones m * t) i = t := by
  induction i generalizing m with
  | zero =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [ones_succ, digit_eq, Nat.pow_zero, Nat.div_one, Nat.add_mul,
          Nat.one_mul, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [ones_succ, digit_eq, Nat.pow_succ, Nat.mul_comm (radix^i),
          ← Nat.div_div_eq_div_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
          Nat.add_mul_div_left _ _ radix_pos, Nat.div_eq_of_lt ht, Nat.zero_add,
          ← digit_eq]
      exact ih (by omega)

theorem carry (a b D : Nat) (pos : 0 < D) :
    (a+b)/D = a/D + b/D ∨ (a+b)/D = a/D + b/D + 1 := by
  have ha := Nat.mod_add_div a D
  have hb := Nat.mod_add_div b D
  have ha' := Nat.mod_lt a pos
  have hb' := Nat.mod_lt b pos
  have h : a+b = a%D+b%D+D*(a/D+b/D) := by
    rw [Nat.mul_add]
    omega
  rw [h,Nat.add_mul_div_left _ _ pos]
  have h2 : (a%D+b%D)/D < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  generalize (a%D+b%D)/D = w at h2 ⊢
  omega

theorem enough_sound {m i v t : Nat} (hi : i < m)
    (pass : (enough v (ones m) t).testBit (signBit i) = true)
    (ht : t ≤ limit) : t ≤ readDigit v i := by
  rw [digit_bit, decide_eq_true_eq] at pass
  unfold enough at pass
  unfold readDigit
  have h := ones_digit (t := 16777216-2*t) hi (by unfold radix; omega)
  rw [digit_eq] at h pass ⊢
  have hc := carry v (ones m * (16777216-2*t)) (radix^i) (Nat.pow_pos radix_pos)
  unfold radix at *
  unfold limit at ht
  omega

theorem guard_bit {m i : Nat} (hi : i < m) :
    (ones m * guardValue).testBit (signBit i) = true := by
  rw [digit_bit,ones_digit hi (by decide)]
  rfl
end S11.Tri
