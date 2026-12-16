import TriRoute
open S11.Tri

example {n : Nat} (z : Live n) (ok : (finalWork n z.out).done) : Resolved Fits := terminal z ok
#print axioms S11.Tri.enough_sound
#print axioms S11.Tri.whole_sound
#print axioms S11.Tri.write_other
#print axioms S11.Tri.step_frame
#print axioms S11.Tri.firstStage
#print axioms S11.Tri.doubled
#print axioms S11.Tri.terminal
