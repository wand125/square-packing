import TriOct

namespace S11.Tri
open Trial
namespace Local
open Trial.Init

def pt (x y : Nat) : Box := ⟨x,x,y,y⟩

/-- Codes 0..3 are the corner marks, 4..7 the side marks, 8..11 the inner dots. -/
def dotBox (i : Nat) : Box :=
  match i with
  | 0 => pt 999000 999000
  | 1 => pt 2878084 999000
  | 2 => pt 2878084 2878084
  | 3 => pt 999000 2878084
  | 4 => pt half 810000
  | 5 => pt 3067084 half
  | 6 => pt half 3067084
  | 7 => pt 810000 half
  | 8 => pt 1700000 1700000
  | 9 => pt 2177084 1700000
  | 10 => pt 2177084 2177084
  | 11 => pt 1700000 2177084
  | _ => pt 0 0

def pointID (i t : Nat) : Nat :=
  match i with
  | 0 | 7 => if t=0 then i else 8
  | 3 => if t=0 then 3 else 11
  | 11 => if t=0 then 8 else 11
  | _ => i

/-- Projection of a fixed mark on one of the four signed normals. -/
def score (m : Box) (j n k : Nat) : Int :=
  let x : Int := nx n k
  let y : Int := ny n k
  match j with
  | 0 => x*m.r+y*m.u
  | 1 => x*m.u-y*m.l
  | 2 => -(x*m.l)-y*m.b
  | _ => y*m.r-x*m.b

abbrev Span := Nat × Nat
def xband (A : Oct) : Span := (A.l,A.r)
def yband (A : Oct) : Span := (A.b,A.u)
def plus (A : Oct) : Span := (A.pl,A.pu)
def minus (A : Oct) : Span := (A.dl,A.du)
def put (x y p d : Span) : Oct := ⟨x.1,x.2,y.1,y.2,p.1,p.2,d.1,d.2⟩
def infs (x y z : Span) : Span :=
  (max x.1 (max y.1 z.1), min x.2 (min y.2 z.2))
def topV (U : Span) (p : Int) := p * (if 0 ≤ p then (U.2 : Int) else U.1)
/-- For negative slack, truncation toward zero gives either a useless cut of
    zero width from the opposite endpoint or an empty interval. -/
def narrow (I J : Span) (p q h : Int) : Span :=
  let slack := topV I p + topV J q - h
  let m := p.natAbs
  let d := (slack.toNat + m - 1) / m
  if p=0 then I else if slack + 2*(m:Int) ≤ 1 then (1,0)
  else if 0 < p then (max I.1 (I.2-d),I.2) else (I.1,min I.2 (I.1+d))

/-- Each pair of directions gives a cut. The last coordinate is x-y+3877084. -/
def refineOct (A : Oct) (p q h : Int) : Oct :=
  let x := xband A
  let y := yband A
  let m := plus A
  let d := minus A
  let u := p+q
  let v := p-q
  let H := 2*h+v*3877084
  put
    (infs (narrow x y p q h) (narrow x m v q h) (narrow x d u (-q) (h-q*3877084)))
    (infs (narrow y x q p h) (narrow y m (q-p) p h) (narrow y d u p (h+p*3877084)))
    (infs (narrow m x q v h) (narrow m y p (q-p) h) (narrow m d u v H))
    (infs (narrow d x (-q) u (h-q*3877084)) (narrow d y p u (h+p*3877084))
      (narrow d m v u H))

/-- Cartesian and diagonal support of the same signed normal.
    Each estimate is valid on its own, even at zero components. -/
def high (A : Oct) (p q : Int) : Int :=
  let dx := xband A
  let dy := yband A
  let alt :=
    if (0 ≤ p ↔ 0 ≤ q) then
      if p.natAbs ≤ q.natAbs then topV (plus A) p + topV dy (q-p)
      else topV (plus A) q + topV dx (p-q)
    else
      if p.natAbs ≤ q.natAbs then topV (minus A) p + topV dy (p+q) - p*3877084
      else topV (minus A) (-q) + topV dx (p+q) + q*3877084
  min (topV dx p + topV dy q) alt

def clip (A : Oct) (p q h : Int) : Oct :=
  if high A p q < h then emptyOct else if h ≤ -high A (-p) (-q) then A
  else refineOct A p q h

def cutAt (A : Oct) (m : Box) (j n k : Nat) : Oct :=
  let h := score m j n k - 500000*(nd n k : Int)
  let x : Int := nx n k
  let y : Int := ny n k
  match j with
  | 0 => clip A x y h
  | 1 => clip A (-y) x h
  | 2 => clip A (-x) (-y) h
  | _ => clip A y (-x) h

def unite (A B : Oct) : Oct :=
  if A.validB then if B.validB then A.join B else A
  else if B.validB then B else emptyOct

def sweep (i t n k j : Nat) (A : Oct) : Oct :=
  if A.validB then
    let m := dotBox (pointID i t)
    unite (cutAt A m j n k) (cutAt A m j n (k+1))
  else emptyOct
end Local

def around (m : Box) : Box :=
  ⟨m.r-707107,m.l+707107,m.u-707107,m.b+707107⟩

def startBox : Start := fun i t n k =>
  let m := Local.dotBox (Local.pointID i t)
  let w := min (Init.wall n k) (Init.wall n (k+1))
  Init.norm (Init.meet (Init.meet ⟨w,Init.cap-w,w,Init.cap-w⟩
    (around m)) (Init.leftSplit i t))

def trimBox : Trim := fun i t n k A =>
  let f := Local.sweep i t n k
  f 3 (f 2 (f 1 (f 0 A)))

end S11.Tri
