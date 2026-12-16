import PairSpec

namespace S11.Trial

def omitted (c : Nat) : Nat := 4 * min c 2
def active (c i : Nat) : Prop := i < 12 ∧ i ≠ omitted c

end S11.Trial
