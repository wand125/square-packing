import PairSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace S11.Trial.Arc

def C (p : ℝ) := (1-p*p)/(1+p*p)
def S (p : ℝ) := 2*p/(1+p*p)
def lin (p x y : ℝ) := C p*x+S p*y
def dot (p q : ℝ) := lin p (C q) (S q)
def det (p q : ℝ) := lin p (S q) (-C q)
def fee (p q : ℝ) := |dot p q|+|det p q|

theorem sq (p : ℝ) : C p ^ 2 + S p ^ 2 = 1 := by
  have h : 0 < 1+p*p := by nlinarith [sq_nonneg p]
  unfold C S
  field_simp
  ring

theorem cn {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : 0 ≤ C p :=
  div_nonneg (by nlinarith) (by positivity)
theorem sn {p : ℝ} (p0 : 0 ≤ p) : 0 ≤ S p := by unfold S; positivity

theorem floor {p q : ℝ} : 1 ≤ fee p q := by
  have a : |dot p q|^2 + |det p q|^2 = 1 := by
    rw [sq_abs, sq_abs]
    calc
      _ = (C p ^ 2 + S p ^ 2) * (C q ^ 2 + S q ^ 2) := by unfold dot det lin;ring
      _ = 1 := by rw [sq,sq,mul_one]
  unfold fee
  nlinarith only [a,abs_nonneg (dot p q),abs_nonneg (det p q),
    mul_nonneg (abs_nonneg (dot p q)) (abs_nonneg (det p q))]

theorem fee_swap (p q : ℝ) : fee p q = fee q p := by
  have u : dot p q = dot q p := by unfold dot lin;ring
  have v : det p q = -det q p := by unfold det lin;ring
  unfold fee
  rw [u,v,abs_neg]

theorem dot_nn {p q : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (c : 0 ≤ q) (d : q ≤ 1) :
    0 ≤ dot p q :=
  add_nonneg (mul_nonneg (cn a b) (cn c d)) (mul_nonneg (sn a) (sn c))

theorem det_nn {p q : ℝ} (a : 0 ≤ p) (b : p ≤ q) : 0 ≤ det p q := by
  have q0 := a.trans b
  have eq : det p q = 2*(q-p)*(1+p*q)/((1+p*p)*(1+q*q)) := by
    unfold det lin C S
    field_simp
    ring
  rw [eq]
  have : 0 ≤ q-p := by linarith
  positivity

theorem lower {p q : ℝ} (a : 0 ≤ p) (b : p ≤ q) (d : q ≤ 1) :
    fee p q = dot p q + det p q := by
  rw [fee,abs_of_nonneg (dot_nn a (b.trans d) (a.trans b) d),abs_of_nonneg (det_nn a b)]

theorem upper {p q : ℝ} (a : 0 ≤ q) (b : q ≤ p) (d : p ≤ 1) :
    fee p q = dot p q - det p q := by
  rw [fee_swap,lower a b d]
  unfold det dot lin
  ring

def X (n i : ℕ) := n*n-i*i
def Y (n i : ℕ) := 2*n*i
def D (n i : ℕ) := n*n+i*i
def arg (n i : ℕ) : ℝ := (i:ℝ)/n

variable {n i j : ℕ}

theorem pos (hn : 0 < n) (i : ℕ) : 0 < (D n i:ℝ) := by unfold D; positivity
theorem lo (n i : ℕ) : 0 ≤ arg n i := by unfold arg; positivity
theorem ld (hn : 0 < n) (h : i < j) : arg n i < arg n j := by
  unfold arg
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

theorem hi (hn : 0 < n) (h : i ≤ n) : arg n i ≤ 1 := by
  rw [arg,div_le_iff₀ (by positivity : 0<(n:ℝ)),one_mul]
  exact_mod_cast h

theorem divides (hn : 0 < n) (h : i ≤ n) :
    C (arg n i)=(X n i:ℝ)/D n i ∧ S (arg n i)=(Y n i:ℝ)/D n i := by
  unfold C S arg X Y D
  rw [Nat.cast_sub (Nat.mul_le_mul h h)]
  push_cast
  constructor <;> field_simp

theorem dual (hn : 0 < n) (h : i ≤ n) (x y : ℝ) :
    (D n i:ℝ)*lin (arg n i) x y=(X n i:ℝ)*x+(Y n i:ℝ)*y := by
  rw [lin,(divides hn h).1,(divides hn h).2]
  have t := pos hn i
  field_simp

theorem subAbs (x y : ℕ) :
    ((x-y:ℕ):ℝ) + ((y-x:ℕ):ℝ) = |(x:ℝ)-y| := by
  rcases le_total x y with t|t
  · rw [Nat.sub_eq_zero_of_le t,Nat.cast_zero,zero_add,Nat.cast_sub t,abs_sub_comm]
    exact (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast t))).symm
  rw [Nat.sub_eq_zero_of_le t,Nat.cast_zero,add_zero,Nat.cast_sub t]
  exact (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast t))).symm

theorem floor_div (x y : ℕ) (h : 0<y) : ((x/y:ℕ):ℝ) ≤ (x:ℝ)/y := by
  rw [le_div_iff₀ (by positivity : 0<(y:ℝ))]
  exact_mod_cast Nat.div_mul_le_self x y

theorem ceil_div (x y : ℕ) (h : 0<y) : (x:ℝ)/y ≤ (( (x+y-1)/y:ℕ):ℝ) := by
  have a := Nat.mod_lt (x+y-1) h
  have b := Nat.mod_add_div (x+y-1) y
  have c : x ≤ ((x+y-1)/y)*y := by rw [Nat.mul_comm]; omega
  rw [div_le_iff₀ (by positivity : 0<(y:ℝ))]
  exact_mod_cast c

structure Blend (l h p : ℝ) where
  a : ℝ
  b : ℝ
  posA : 0 ≤ a
  posB : 0 ≤ b
  ge : 1 ≤ a+b
  le : a+b ≤ 1+(h-l)^2/2
  eq : ∀ x y, lin p x y = a*lin l x y + b*lin h x y

theorem blend {l h p : ℝ} (i : 0 ≤ l) (d : l < h) (a : l ≤ p) (b : p ≤ h) :
    Nonempty (Blend l h p) := by
  have h0 := i.trans d.le
  have p0 := i.trans a
  have x : 0 ≤ p-l := sub_nonneg.mpr a
  have y : 0 ≤ h-p := sub_nonneg.mpr b
  have z : 0 < h-l := sub_pos.mpr d
  let v := (1+p*p)*(1+l*h)
  have v1 : 1 ≤ v := by
    unfold v
    nlinarith only [mul_nonneg p0 p0, mul_nonneg i h0,
      mul_nonneg (mul_nonneg p0 p0) (mul_nonneg i h0)]
  have v0 : 0 < v := by linarith
  let A := (h-p)*(1+h*p)*(1+l*l)/((h-l)*v)
  let B := (p-l)*(1+l*p)*(1+h*h)/((h-l)*v)
  have sum : A+B=1+2*(p-l)*(h-p)/v := by
    unfold A B v
    field_simp
    ring
  refine ⟨A,B,by unfold A; positivity,by unfold B; positivity,?_,?_,?_⟩
  · rw [sum]
    exact le_add_of_nonneg_right (by positivity)
  · rw [sum]
    apply add_le_add_right
    rw [div_le_iff₀ v0]
    nlinarith only [sq_nonneg (p*2-l-h),mul_nonneg (sq_nonneg (h-l)) (sub_nonneg.mpr v1)]
  · intro X Y
    unfold lin C S A B v
    field_simp
    ring

namespace Blend
variable {l h p q : ℝ} (u : Blend l h p)

include u in
theorem mix_lt {x y X Y : ℝ} (a : x < X) (b : y < Y) :
    u.a*x+u.b*y < u.a*X+u.b*Y := by
  rcases eq_or_lt_of_le u.posA with z|z
  · rw [← z,zero_mul,zero_mul,zero_add,zero_add]
    exact mul_lt_mul_of_pos_left b (by linarith only [u.ge,z])
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left a z) (mul_le_mul_of_nonneg_left b.le u.posB)

include u in
theorem lower_bound {x y z : ℝ} (p : 0 ≤ z) (l : z ≤ x) (h : z ≤ y) :
    z ≤ u.a*x+u.b*y := by
  linarith only [mul_le_mul_of_nonneg_left l u.posA, mul_le_mul_of_nonneg_left h u.posB,
    mul_le_mul_of_nonneg_right u.ge p]

theorem fee_eq (i : 0 ≤ l) (d : h ≤ 1) (a : l ≤ p) (b : p ≤ h)
    (c : 0 ≤ q) (e : q ≤ 1) (side : h ≤ q ∨ q ≤ l) :
    fee p q = u.a*fee l q + u.b*fee h q := by
  rcases side with t | t
  · rw [lower (i.trans a) (b.trans t) e,lower i (a.trans (b.trans t)) e,
      lower (i.trans (a.trans b)) t e]
    unfold dot det
    rw [u.eq,u.eq]
    ring
  · rw [upper c (t.trans a) (b.trans d),upper c t (a.trans (b.trans d)),
      upper c (t.trans (a.trans b)) d]
    unfold dot det
    rw [u.eq,u.eq]
    ring

include u in
theorem endpoint (i : 0 ≤ l) (d : h ≤ 1) (a : l ≤ p) (b : p ≤ h)
    (c : 0 ≤ q) (e : q ≤ 1) (side : h ≤ q ∨ q ≤ l) :
    min (fee q l) (fee q h) ≤ fee q p := by
  rw [fee_swap q p,fee_swap q l,fee_swap q h,u.fee_eq i d a b c e side]
  exact u.lower_bound (by unfold fee; positivity) (min_le_left _ _) (min_le_right _ _)

end Blend

def feeBase (p c d : ℝ) (over : Bool) : ℝ :=
  if over then 1000000 else 500000 * (1 + min (fee p c) (fee p d))

def demand (p c d gap : ℝ) (over : Bool) : ℝ := feeBase p c d over - 500000 * gap^2

theorem sufficient {l h p c d q : ℝ} {over : Bool}
    (u : Blend l h p) (i : 0 ≤ l) (j : h ≤ 1) (a : l ≤ p) (b : p ≤ h)
    (c0 : 0 ≤ c) (cd : c < d) (d1 : d ≤ 1) (b0 : c ≤ q) (b1 : q ≤ d)
    (side : over = false → h ≤ c ∨ d ≤ l) :
    u.a * demand l c d (h-l) over + u.b * demand h c d (h-l) over ≤
        500000 * (1+fee p q) := by
  have s : (u.a+u.b)*((h-l)^2) ≥ (h-l)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right u.ge (sq_nonneg (h-l))]
  cases over with
  | true =>
    simp [demand,feeBase]
    nlinarith only [s,u.le,show 1 ≤ fee p q from floor]
  | false =>
    have out := side rfl
    have lh := a.trans b
    obtain ⟨v⟩ := blend c0 cd b0 b1
    have left := v.endpoint c0 d1 b0 b1 i (lh.trans j)
      (show d ≤ l ∨ l ≤ c by rcases out with x|x; exact .inr (lh.trans x); exact .inl x)
    have right := v.endpoint c0 d1 b0 b1 (i.trans lh) j
      (show d ≤ h ∨ h ≤ c by rcases out with x|x; exact .inr x; exact .inl (x.trans lh))
    have mid := u.fee_eq i j a b (c0.trans b0) (b1.trans d1)
      (show h ≤ q ∨ q ≤ l by rcases out with x|x;exact .inl (x.trans b0);exact .inr (b1.trans x))
    simp [demand,feeBase]
    nlinarith only [s,u.le,mid,sq_nonneg (h-l),
      mul_le_mul_of_nonneg_left left u.posA, mul_le_mul_of_nonneg_left right u.posB]

theorem project {l h p c d q x y : ℝ} {over : Bool}
    (i : 0 ≤ l) (j : h ≤ 1) (lg : l < h) (a : l ≤ p) (b : p ≤ h)
    (c0 : 0 ≤ c) (cd : c < d) (d1 : d ≤ 1) (b0 : c ≤ q) (b1 : q ≤ d)
    (side : over = false → h ≤ c ∨ d ≤ l)
    (axis : 500000 * (1+fee p q) ≤ lin p x y) :
    demand l c d (h-l) over ≤ lin l x y ∨ demand h c d (h-l) over ≤ lin h x y := by
  obtain ⟨u⟩ := blend i lg a b
  have e := (sufficient u i j a b c0 cd d1 b0 b1 side).trans axis
  rw [u.eq] at e
  by_contra! z
  exact (not_lt_of_ge e) (u.mix_lt z.1 z.2)

end S11.Trial.Arc
