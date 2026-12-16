import TriGuardSound

open S11.Trial S11.Tri

example {i t n k mask : Nat} {a : Tile} {A : Oct}
    (hi : active 2 i) (ht : t < countTag i) (hn : 0 < n) (hu : n ≤ 320)
    (hk : k < n) (f : Fits i t a) (b : a.band n k (k+1)) (z : A.holds a) :
    (screen i t n k mask A).holds a :=
  screen_sound hi ht hn hu hk f b z

example (schedule : Nat → Nat → Nat → Nat → Nat) :
    TrimSound Fits (postBox schedule) := post_sound schedule

#print axioms S11.Tri.screen_sound
#print axioms S11.Tri.post_sound
#print axioms S11.Trial.Arc.selected
