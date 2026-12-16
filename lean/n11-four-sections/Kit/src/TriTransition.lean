import TriWork

namespace S11.Tri
open S11.Trial

def cuts (i : Nat) (parent : Option Oct) :=
  if parent.isSome then 0 else if i = 9 ∨ i = 10 then 2 else 0

/-- The prefix sum of deletion flags is only a proposed address.
    The landing and live-slot tests below are performed at that address. -/
def twinBegin (a : Pack) (p : Nat) := 2 * (p - digit (2 * a.gone * ones a.m) p)

def lands (s : Pack) (p t k : Nat) (A : Oct) :=
  Nat.blt p s.m && !(s.gone.testBit (signBit p)) && Nat.beq (s.tag p) t &&
  Nat.beq (s.lo p) k && Nat.beq (s.hi p) (k+1) && (s.box p).restricts A

def localChain (s : Pack) (p i t n k mask : Nat) : Nat → Oct → Bool
  | 0, A =>
    let B := screen i t n k mask A
    !A.validB || (!B.validB || lands s p t k B)
  | d+1, A =>
    !A.validB || (A.bounded && localChain s p i t n k mask d (localUpdate i t n k A))

def xcut (A : Box) (m j : Nat) := A.l+(A.r-A.l)*j/m
def slice (A : Box) (m j : Nat) : Box :=
  ⟨xcut A m j,xcut A m (j+1),A.b,A.u⟩

def transfer (s : Pack) (v q m j i t n k : Nat) (b : Box) (parent : Option Oct) :=
  let p := if m=1 then q else 2*q+j+(q+1)/n
  let z := if parent.isSome then (v >>> (3*q)) &&& 7 else (v >>> (9*(m*q+j))) &&& 511
  let M := Oct.rectify b
  let A := match parent with | none => M | some P => M.meet P
  Nat.ble b.l 3877084 && Nat.ble b.r 3877084 && Nat.ble b.b 3877084 && Nat.ble b.u 3877084 &&
  localChain s p i t n k (z >>> 3) (z &&& 7) A

def place (s : Pack) (q i t n k : Nat) (parent : Option Oct) :=
  let B := startBox i t n k
  let A := match parent with | none => B | some P => Init.meet B P.rect
  let m := cuts i parent + 1
  !Init.valid A || (List.range m).all
    (fun j => transfer s s.schedule q m j i t n k (slice A m j) parent)

def entryWork (n : Nat) (s : Board) : Work :=
  ⟨fun i => n*countTag i,fun i q => place (s i) q i (q/n) n (q%n) none⟩

def doubleWork (n : Nat) (s w : Board) : Work :=
  ⟨fun i => (s i).m,fun i p =>
    let a := s i
    let k := a.lo p
    let t := a.tag p
    let P := some (a.box p)
    a.gone.testBit (signBit p) || (Nat.blt k n && Nat.beq (a.hi p) (k+1) &&
      place (w i) (twinBegin a p) i t (n+n) (k+k) P &&
      place (w i) (twinBegin a p+1) i t (n+n) (k+k+1) P)⟩

def finalWork (n : Nat) (s : Board) : Work :=
  ⟨fun i => (s i).m,fun i p =>
    let a := s i
    let k := a.lo p
    a.gone.testBit (signBit p) || (Nat.blt k n && Nat.beq (a.hi p) (k+1) &&
      Init.finish i n k (a.box p).rect)⟩

/-- No monotonicity of the intermediate cuts is needed. -/
theorem in_slice {f : Nat → ℝ} {x : ℝ} {m : Nat} (hm : 0 < m)
    (hl : f 0 ≤ x) (hu : x ≤ f m) :
    ∃ j, j < m ∧ f j ≤ x ∧ x ≤ f (j+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases le_total (f m) x with h|h
    · exact ⟨m,Nat.lt_succ_self _,h,hu⟩
    · by_cases e : m=0
      · subst m; exact ⟨0,Nat.zero_lt_succ _,hl,hu⟩
      · obtain ⟨j,hj,fj,tj⟩ := ih (by omega) h
        exact ⟨j,Nat.lt_succ_of_lt hj,fj,tj⟩

theorem base_band {x : Tile} {n : Nat} (hn : 0 < n)
    (h : 0 ≤ x.p ∧ x.p ≤ 1) : ∃ k, k < n ∧ x.band n k (k+1) := by
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have low : ((0:Nat):ℝ) ≤ n*x.p := by
    rw [Nat.cast_zero]
    exact mul_nonneg hn' h.1
  have high : (n:ℝ)*x.p ≤ n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.2 hn'
  exact in_slice (f:=fun i => (i:ℝ)) hn low high

theorem double_band {x : Tile} {n k : Nat} (h : x.band n k (k+1)) :
    x.band (n+n) (k+k) (k+k+1) ∨ x.band (n+n) (k+k+1) (k+k+1+1) := by
  have a : ((k+k:Nat):ℝ) ≤ ((n+n:Nat):ℝ)*x.p := by
    rw [Nat.cast_add,Nat.cast_add,add_mul]
    exact add_le_add h.1 h.1
  have b : ((n+n:Nat):ℝ)*x.p ≤ ((k+k+1+1:Nat):ℝ) := by
    rw [show k+k+1+1=(k+1)+(k+1) by omega, Nat.cast_add n n,
        Nat.cast_add (k+1) (k+1),add_mul]
    exact add_le_add h.2 h.2
  rcases le_total (((n+n:Nat):ℝ)*x.p) ((k+k+1:Nat):ℝ) with e|e
  · exact Or.inl ⟨a,e⟩
  · exact Or.inr ⟨e,b⟩

theorem has_slice {A : Box} {x : Tile} {m : Nat} (p : A.holds x) (h : 0 < m) :
    ∃ j, j < m ∧ (slice A m j).holds x := by
  have v := Nat.cast_le.mp (p.1.trans p.2.1)
  have low : xcut A m 0 = A.l := by simp [xcut]
  have high : xcut A m m = A.r := by
    unfold xcut
    rw [Nat.mul_div_cancel _ h]
    omega
  obtain ⟨j,lt,a,b⟩ := in_slice (x:=x.x) (f:=fun i => (xcut A m i:ℝ)) h
    (by simpa only [low] using p.1) (by simpa only [high] using p.2.1)
  exact ⟨j,lt,a,b,p.2.2⟩

end S11.Tri
