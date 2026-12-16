import GeoNat

namespace S11.Tri
open S11.Trial

/-- Coordinates in millionths. The last interval encloses x-y+3877084. -/
structure Oct where
  l : Nat
  r : Nat
  b : Nat
  u : Nat
  pl : Nat
  pu : Nat
  dl : Nat
  du : Nat

def Oct.rect (A : Oct) : Box := ⟨A.l,A.r,A.b,A.u⟩
def emptyOct : Oct := ⟨3877084,0,3877084,0,7754168,0,7754168,0⟩
def Oct.valid (A : Oct) : Prop :=
  A.l ≤ A.r ∧ A.b ≤ A.u ∧ A.pl ≤ A.pu ∧ A.dl ≤ A.du
def Oct.bound (A : Oct) : Prop :=
  A.l ≤ 3877084 ∧ A.r ≤ 3877084 ∧ A.b ≤ 3877084 ∧ A.u ≤ 3877084 ∧
  A.pl ≤ 7754168 ∧ A.pu ≤ 7754168 ∧ A.dl ≤ 7754168 ∧ A.du ≤ 7754168
def Oct.subset (R A : Oct) : Prop :=
  A.l ≤ R.l ∧ R.r ≤ A.r ∧ A.b ≤ R.b ∧ R.u ≤ A.u ∧
  A.pl ≤ R.pl ∧ R.pu ≤ A.pu ∧ A.dl ≤ R.dl ∧ R.du ≤ A.du
def Oct.tight (A R : Oct) : Prop := ¬R.valid ∨ R.subset A
def Oct.holds (A : Oct) (a : Tile) : Prop :=
  A.rect.holds a ∧ A.pl ≤ a.x+a.y ∧ a.x+a.y ≤ A.pu ∧
  A.dl ≤ a.x-a.y+3877084 ∧ a.x-a.y+3877084 ≤ A.du

def countTag : Nat → Nat
  | 0 | 3 | 7 | 11 => 2
  | 8 => 0
  | _ => 1

/-- Five bits, one for each possible unused mark in the order 11,8,0,3,7. -/
def bits (i t : Nat) : Nat :=
  match i with
  | 0 => if t=0 then 27 else 4
  | 3 => if t=0 then 23 else 8
  | 7 => if t=0 then 15 else 16
  | 11 => if t=0 then 9 else 22
  | _ => 31

def compatible (i t j u : Nat) : Prop := (bits i t &&& bits j u) ≠ 0

abbrev Property := Nat → Nat → Tile → Prop
abbrev Start := Nat → Nat → Nat → Nat → Box
abbrev Trim := Nat → Nat → Nat → Nat → Oct → Oct
abbrev Probe := Oct → Oct → Oct → Nat → Int → Int → Bool
abbrev Test := Nat → Nat → Nat → Nat → Oct → Oct → Oct → Bool

/-- A tag is fixed for each actual tile throughout the three levels. -/
def Admitted (F : Property) (x : Nat → Tile) (t : Nat → Nat) : Prop :=
  (∀ i, active 2 i → t i < countTag i ∧ F i (t i) (x i) ∧ 0 ≤ (x i).p ∧ (x i).p ≤ 1) ∧
  (∀ i j, active 2 i → active 2 j → i ≠ j →
    compatible i (t i) j (t j) ∧ apart (x i) (x j))

def StartSound (F : Property) (start : Start) : Prop :=
  ∀ {i t n k : Nat} {a : Tile}, active 2 i → t < countTag i →
    0 < n → n ≤ 320 → k < n → F i t a → a.band n k (k+1) →
    (start i t n k).holds a

def TrimSound (F : Property) (trim : Trim) : Prop :=
  ∀ {i t n k : Nat} {a : Tile} {A : Oct}, active 2 i → t < countTag i →
    0 < n → n ≤ 320 → k < n → A.bound → F i t a → a.band n k (k+1) →
    A.holds a → (trim i t n k A).holds a

def ProbeSound (test : Probe) : Prop :=
  ∀ {A B R : Oct} {H : Nat} {x y : Int} {a b : Tile},
    A.bound → B.bound → R.bound → A.tight R → A.holds a → B.holds b →
    test A B R H x y = true →
    (H : ℝ) ≤ (x : ℝ)*(a.x-b.x) + (y : ℝ)*(a.y-b.y) → R.holds a

def PairSound (test : Test) : Prop :=
  ∀ {n k l h : Nat} {A B R : Oct} {a b : Tile},
    0 < n → n ≤ 320 → k < n → l < h → h ≤ n →
    A.bound → B.bound → R.bound → A.tight R →
    a.band n k (k+1) → b.band n l h →
    A.holds a → B.holds b → apart a b →
    test n k l h A B R = true → R.holds a

end S11.Tri
