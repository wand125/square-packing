import TriGuard

namespace S11.Tri
open Trial

namespace Local
/-- Candidate dots that cannot lie in this piece's interior, in mask order.
    A diagonal pair remains possible in slots 9 and 10. -/
def forbidden (i t : Nat) : List Nat :=
  match i with
  | 0 => if t=0 then [4,9,7] else [0,4,7,9,10,11]
  | 1 => [4,5,9]
  | 2 => [5,6,10]
  | 3 => if t=0 then [6,7,10] else [6,3,7,8,9,10]
  | 4 => [1,9]
  | 5 => [1,2,9,10]
  | 6 => [2,10]
  | 7 => if t=0 then [9] else [0,4,7,9,10,11]
  | 9 => [4,1,5,8,10]
  | 10 => [5,2,6,9,11]
  | 11 => if t=0 then [0,4,7,9,10] else [6,3,7,8,9,10]
  | _ => []

/-- Move the separating line halfway from the other centre to ours.
    Integer division rounds the lower bound outward, keeping contact. -/
def against (A : Oct) (m : Box) (n k : Nat) : Oct :=
  let x : Int := Init.nx n k
  let y : Int := Init.ny n k
  let w : Int := ↑(height n k 0 0 1 true / 2)
  let test (p q : Int) := clip A p q (p*m.l+q*m.b+w)
  unite (unite (test x y) (test (-y) x)) (unite (test (-x) (-y)) (test y (-x)))

def screenList (n k : Nat) : List Nat → Nat → Oct → Oct
  | [], _, A => A
  | j::js, mask, A =>
    if mask = 0 then A else
    let B := if mask % 2 = 1 then
      unite (against A (dotBox j) n k) (against A (dotBox j) n (k+1)) else A
    screenList n k js (mask >>> 1) B
end Local

def screen : Guard := fun i t n k mask A =>
  if mask = 0 then A else Local.screenList n k (Local.forbidden i t) mask A

/-- Postprocessing may choose any submask at any update. -/
def postBox (mask : Nat → Nat → Nat → Nat → Nat) : Trim := fun i t n k A =>
  screen i t n k (mask i t n k) (trimBox i t n k A)

end S11.Tri
