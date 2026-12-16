import TriPatch
open S11.Tri
example : PairSound compareGroup := accelerated_sound natProbe_sound
example {n : Nat} (z : Live n) (t : Board) (b q v : Nat)
    {x u} (a : Admitted Fits x u) (h : replay n t b q v z.out 0 [] = true) :
    Frame n x u t := replay_sound z.pos z.cap h a (z.kept a)
#print axioms S11.Tri.accelerated_sound
#print axioms S11.Tri.replay_sound
#print axioms S11.Tri.advance
