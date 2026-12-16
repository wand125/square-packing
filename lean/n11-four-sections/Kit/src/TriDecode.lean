import TriWords

namespace S11.Tri.Layers

def read (a p w : Nat) := Nat.land (a >>> p) ((1 <<< w)-1)
def field (a i w : Nat) := read a (i*w) w

/-- Each descriptor gives an exclusive end, intercept, stride and selector width. -/
def descriptor (b i : Nat) :=
  let earlier := fun j => Nat.blt i (read b (32+38*j) 11)
  let k := bif earlier 3 then
      (bif earlier 1 then (bif earlier 0 then 0 else 1) else (bif earlier 2 then 2 else 3))
    else (bif earlier 5 then (bif earlier 4 then 4 else 5) else (bif earlier 6 then 6 else 7))
  read b (43+38*k) 27

/-- Each lane selects a slot in the current opponent, never the proposed endpoint. -/
def slotOf (w v : Nat) : Nat → Nat :=
  bif Nat.beq w 0 then (fun _ => Nat.land v 255) else
  bif Nat.beq w 7 then (fun j => field v j 8) else
  bif Nat.blt w 3 then
    let ix := v <<< w
    let refs := v >>> (9*w)
    fun j => field refs (field ix j w) 8
  else
    let base := Nat.land v 255
    fun j => base + read v (8+j*w) w

def entry (s : Pack) (w v : Nat) : Group :=
  let f := slotOf w v
  ⟨s.lo (f 0),s.hi (f 1),
    ⟨readDigit s.xl (f 2),limit-readDigit s.xu (f 3),
     readDigit s.yb (f 4),limit-readDigit s.yu (f 5),
     readDigit s.pl (f 6),limit-readDigit s.pu (f 7),
     readDigit s.dl (f 8),limit-readDigit s.du (f 9)⟩⟩

/-- New references may be literals or indices into the recurrent entries. -/
def additions (s : Pack) (b r : Nat) : Nat → Nat → List Group × Nat
  | 0,v => ([],v)
  | k+1,v =>
    let push := fun (g : Group) (width : Nat) =>
      let z := additions s b r k (v >>> width)
      (g :: z.1,z.2)
    if v.testBit 0 then
      let d := read b (43+38*read v 1 3) 27
      let w := read d 17 7
      push (entry s (read d 24 3) (read v 4 w)) (4+w)
    else
      let i := read v 1 r
      let d := descriptor b i
      let w := read d 17 7
      push (entry s (read d 24 3) (read b (read d 0 17+i*w) w)) (1+r)

/-- All groups are tested in the new comparison, including those retained. -/
def sift (emit : Nat → List Group × Nat) : List Group → Nat → List Group × Nat
  | [],v => emit v
  | g::gs,v =>
    let z := sift emit gs (v >>> 1)
    if v.testBit 0 then (g :: z.1,z.2) else z

def edits (s : Pack) (b len kind : Nat) (old : List Group) (v : Nat) :=
  let more := additions s b (Nat.land b 15) len
  if kind=0 then more v else if kind=1 then sift more old v else
  let z := more (if kind=2 then v >>> 6 else v)
  let earlier := if kind=2 then old.take (read v 0 6) else old
  (earlier ++ z.1,z.2)

/-- The i-th lane stores the number of lower set bits of a byte mask. -/
def ranks (m : Nat) : Nat :=
  let u := 43557472234441965424307564606143227527169
  let v := 22301085486089920167905467806764065303363585
  Nat.shiftLeft (Nat.mul (Nat.land (Nat.mul m u) v) v) 16

def blend (a z : Oct) (take fresh word : Nat) : Oct :=
  let rr := ranks fresh
  let get := fun i x y =>
    bif Nat.beq (Nat.land take (1 <<< i)) 0 then x else
    bif Nat.beq (Nat.land fresh (1 <<< i)) 0 then y else field word (read rr (16*i) 4) 23
  ⟨get 0 a.l z.l, get 1 a.r z.r, get 2 a.b z.b, get 3 a.u z.u,
   get 4 a.pl z.pl, get 5 a.pu z.pu, get 6 a.dl z.dl, get 7 a.du z.du⟩

end S11.Tri.Layers
namespace S11.Tri

open Layers in
/-- The proposed endpoint is input data only. The old state supplies all premises. -/
def decodeTo (t : Board) (prev : Nat) (old : List Group) : Decode := fun b x s =>
  let key := if x.testBit 0 then
    (if x.testBit 1 then read x 2 16 else prev + 256*(2+read x 2 4)) else prev + 256
  let v := x >>> (if x.testBit 0 then (if x.testBit 1 then 18 else 6) else 1)
  let i := Nat.land key 15
  let j := read key 4 4
  let p := read key 8 8
  let mode := read v 10 2
  let f := bif Nat.beq mode 3 then read v 20 8 else 0
  let pos := bif Nat.blt mode 2 then 12 else
    bif Nat.beq mode 2 then 20 else 28 + 23*read (ranks f) 128 4
  let z := (t i).box p
  let raw := bif Nat.beq mode 0 then emptyOct else bif Nat.beq mode 1 then z else
    blend ((s i).box p) z (read v 12 8) f (v >>> 28)
  let d := edits (s j) b (read v 1 7) (read v 8 2) old (v >>> pos)
  ⟨i,j,p,v.testBit 0,raw,d.1,d.2⟩

def Command.address (e : Command) := e.i + 16*e.j + 256*e.slot

end S11.Tri
