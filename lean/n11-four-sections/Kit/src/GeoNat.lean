import CoverSpec

namespace S11.Trial.Init

def cap : Nat := 3877084
def half : Nat := 1938542
def emptyBox : Box := ⟨cap,0,cap,0⟩
def valid (A : Box) := Nat.ble A.l A.r && Nat.ble A.b A.u
def norm (A : Box) := if valid A then A else emptyBox
def meet (A B : Box) : Box := ⟨max A.l B.l,min A.r B.r,max A.b B.b,min A.u B.u⟩

def nx (n k : Nat) := n*n-k*k
def ny (n k : Nat) := 2*n*k
def nd (n k : Nat) := n*n+k*k
def wall (n k : Nat) := (nx n k+ny n k)*500000/nd n k

def leftSplit (i t : Nat) : Box :=
  ⟨0,cap,0,if i=7 ∧ t=0 then half else cap⟩

/-- Ordered as in Near. Shift each slope interval by one, then scale by 1000. -/
structure Window where
  rect : Box
  lo : Nat
  hi : Nat

def target : Nat → Window
  | 0 => ⟨⟨450000,550000,3327084,3427084⟩,950,1050⟩
  | 1 => ⟨⟨450000,550000,450000,550000⟩,950,1050⟩
  | 2 => ⟨⟨3350000,3378000,1320000,1370000⟩,950,1050⟩
  | 3 => ⟨⟨2327084,2427084,3327084,3427084⟩,950,1050⟩
  | 4 => ⟨⟨3327084,3427084,3327084,3427084⟩,950,1050⟩
  | 5 => ⟨⟨3350000,3378000,2340000,2390000⟩,950,1050⟩
  | 6 => ⟨⟨1439000,1470000,2580000,2620000⟩,1790,1930⟩
  | 7 => ⟨⟨2182000,2202000,1900000,1930000⟩,1800,1870⟩
  | 8 => ⟨⟨700000,720000,1910000,1960000⟩,1769,1920⟩
  | 9 => ⟨⟨1430000,1460000,1230000,1270000⟩,1750,1880⟩
  | _ => ⟨⟨2320000,2390000,694000,730000⟩,1680,1950⟩

/-- One common return map, a half-turn, for every admissible tag. -/
def place : Nat → Nat
  | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 8
  | 6 => 10 | 7 => 5 | 8 => 0 | 9 => 6 | 10 => 9 | _ => 7

def inside (t A : Box) :=
  Nat.ble (t.l+A.r+1) cap && Nat.ble (cap+1) (t.r+A.l) &&
  Nat.ble (t.b+A.u+1) cap && Nat.ble (cap+1) (t.u+A.b)

def angle (t : Window) (neg : Bool) (x y : Nat) :=
  Nat.ble (y+1) x &&
    if neg then
      Nat.ble (t.lo*x+1000*y) (1000*x) && Nat.ble (1000*x) (t.hi*x+1000*y)
    else
      Nat.ble (t.lo*x) (1000*x+1000*y) && Nat.ble (1000*x+1000*y) (t.hi*x)

def passes (t : Window) (neg horizontal : Bool) (n k : Nat) :=
  if horizontal then angle t neg (nx n k) (ny n k)
  else angle t (!neg) (ny n k) (nx n k)

def finish (i n k : Nat) (A : Box) :=
  let t := target (place i)
  let horizontal := Nat.ble (ny n k+1) (nx n k)
  inside t.rect A && passes t false horizontal n k && passes t false horizontal n (k+1)

end S11.Trial.Init
