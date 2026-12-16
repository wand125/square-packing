import TriDigitProof

namespace S11.Tri

theorem select_bit (p k x y : Nat) :
    (selectLow p x y).testBit k = if k < lowBit p then x.testBit k else y.testBit k := by
  simp only [selectLow,Nat.testBit_xor,Nat.testBit_and,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one]
  by_cases h : k < lowBit p <;> cases x.testBit k <;> cases y.testBit k <;> simp [h]

theorem select_read (p i x y : Nat) :
    readDigit (selectLow p x y) i = readDigit (if i < p then x else y) i := by
  suffices h : digit (selectLow p x y) i = digit (if i < p then x else y) i by
    simp only [readDigit,h]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [digit,show 33554431 = (2:Nat)^25-1 by decide,Nat.testBit_and,
    Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,select_bit]
  by_cases h : k < 25
  · simp only [show lowBit i+k < lowBit p ↔ i < p by unfold lowBit; omega]
    split <;> rfl
  · simp [h]

theorem read_put_self (v i x : Nat) (hx : x ≤ limit) :
    readDigit (put v i x) i = x := by
  have h : 2*x < 2^25 := by unfold limit at hx; omega
  rw [put,select_read,if_neg (by omega),select_read,if_pos (by omega)]
  rw [readDigit,digit,Nat.shiftLeft_shiftRight,show 33554431=(2:Nat)^25-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]
  omega

theorem read_put_other (v x i j : Nat) (hn : i ≠ j) :
    readDigit (put v i x) j = readDigit v j := by
  rw [put,select_read]
  by_cases h : j < i
  · rw [if_pos h]
  · rw [if_neg h,select_read,if_neg (by omega)]

end S11.Tri
