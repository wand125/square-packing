import TriGeoNat

namespace S11.Tri
open Trial

/-- The mask selects forbidden interior points certified for the current tag. -/
abbrev Guard := Nat → Nat → Nat → Nat → Nat → Oct → Oct

def GuardSound (F : Property) (g : Guard) : Prop :=
  ∀ {i t n k mask : Nat} {a : Tile} {A : Oct}, active 2 i → t < countTag i →
    0 < n → n ≤ 320 → k < n → F i t a → a.band n k (k+1) →
    A.holds a → (g i t n k mask A).holds a

end S11.Tri
