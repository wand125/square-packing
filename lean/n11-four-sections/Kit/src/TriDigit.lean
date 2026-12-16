namespace S11.Tri
def radix : Nat := 33554432
def guardValue : Nat := 16777216
def limit : Nat := 8388607
def lowBit (i : Nat) := 25*i
def signBit (i : Nat) := lowBit i + 24
def ones (m : Nat) := ((1 <<< (25*m))-1)/33554431
def digit (v i : Nat) := (v >>> lowBit i) &&& 33554431
def readDigit (v i : Nat) := (digit v i+1)/2
def enough (v coeff t : Nat) := v + coeff * (16777216-2*t)
/-- Select all bits below slot p from x, the rest from y. -/
def selectLow (p x y : Nat) :=
  y ^^^ ((x ^^^ y) &&& ((1 <<< lowBit p)-1))

def put (v i x : Nat) :=
  selectLow i v (selectLow (i+1) ((2*x) <<< lowBit i) v)
end S11.Tri
