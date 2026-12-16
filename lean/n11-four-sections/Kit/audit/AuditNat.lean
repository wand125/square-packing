import TriNat
open S11.Tri
example : ProbeSound natProbe := natProbe_sound
example : natProbe ⟨100,200,100,200,200,400,3876984,3877184⟩
    ⟨0,0,0,0,0,0,3877084,3877084⟩
    ⟨130,200,100,200,200,400,3876984,3877184⟩
    130 1 0 = true := by decide +kernel
example : natProbe ⟨100,200,100,200,200,400,3876984,3877184⟩
    ⟨0,0,0,0,0,0,3877084,3877084⟩
    ⟨131,200,100,200,200,400,3876984,3877184⟩
    130 1 0 = false := by decide +kernel
#print axioms S11.Tri.natProbe_sound
