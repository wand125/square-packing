import TriPatch
import TriTransition

namespace S11.Tri
open Layers

def blank : Pack := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def board (ps : List Pack) : Board := fun i => ps[i]?.getD blank

def fresh (m c0 schedule kl xl xu yb yu pl pu dl du : Nat) : Pack :=
  ⟨m,c0,schedule,kl,16777212 * ones m - kl,xl,xu,yb,yu,pl,pu,dl,du,0⟩

/-- Each span of equal tags selects one translated, possibly reflected column. -/
def shade (atlas m code : Nat) :=
  let w := read code 17 5
  let v := if w=0 then 0 else spread w 8 (read atlas (read code 0 17) (m*w))
  let c := read code 23 23 * ones m
  2 * (if code.testBit 22 then c-v else c+v)

def initialPack (atlas m c0 schedule kl xl xu yb yu pl pu dl du : Nat) : Pack :=
  let f := fun z => shade atlas c0 z + (shade atlas (m-c0) (z >>> 46) <<< lowBit c0)
  fresh m c0 schedule kl (f xl) (f xu) (f yb) (f yu) (f pl) (f pu) (f dl) (f du)

/-- Retain only live slots and duplicate each retained digit. -/
def twins : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | p+1,g,x =>
    let tail := twins p (g >>> 25) (x >>> 25)
    if g.testBit 24 then tail else
    Nat.land x 33554431 * 33554433 + (tail <<< 50)

def children (s : Pack) (schedule xl xu yb yu pl pu dl du : Nat) : Pack :=
  let m := twinBegin s s.m
  let f := fun x v => renew 0 (twins s.m s.gone x) v
  let angles := 2 * twins s.m s.gone s.kl + 67108864 * (ones m / 33554433)
  fresh m (twinBegin s s.c0) schedule angles (f s.xl xl) (f s.xu xu)
    (f s.yb yb) (f s.yu yu) (f s.pl pl) (f s.pu pu) (f s.dl dl) (f s.du du)

end S11.Tri
