import TriPlane

namespace S11.Tri
open S11.Trial Local

namespace Pressure

/-- A pair represents its first component minus its second. Only the two
    input coefficients need a case split on Int. -/
abbrev Balance := Nat × Nat
def parts : Int → Balance
  | .ofNat n => (n,0)
  | .negSucc n => (0,n.succ)
def rev (a : Balance) : Balance := (a.2,a.1)
def add (a b : Balance) : Balance := (a.1+b.1,a.2+b.2)
def offset (a : Balance) : Balance := (a.1*3877084,a.2*3877084)
def norm (a : Balance) : Balance := (a.1-a.2,a.2-a.1)
def larger (a b : Balance) := if Nat.ble (a.2+b.1) (a.1+b.2) then a else b

/-- The same adjacent diagonal basis as in Local.high, including ties. -/
def choose (p q xm ym xd yd : Balance) :=
  let y := Nat.ble (p.1+p.2) (q.1+q.2)
  if Nat.beq p.1 0 == Nat.beq q.1 0 then
    if y then ym else xm
  else if y then yd else xd

def lower (I J : Span) (p q : Balance) : Balance :=
  (p.1*I.1+q.1*J.1,p.2*I.2+q.2*J.2)
def threshold (B : Oct) (H : Nat) (p q u v : Balance) :=
  let x := xband B
  let y := yband B
  let m := plus B
  let d := minus B
  let t := choose p q (lower x m v q) (lower y m (rev v) p)
    (add (lower x d u (rev q)) (offset q)) (add (lower y d u p) (offset (rev p)))
  add (H,0) (larger (lower x y p q) t)

/-- For t ≤ p*x + q*y, this bounds the available slack from above.
    Both coordinates use this same number. -/
def slack (I J : Span) (p q t : Balance) : Balance :=
  (p.1*I.2+q.1*J.2+t.2,p.2*I.1+q.2*J.1+t.1)
def dead (s : Balance) := Nat.blt s.1 s.2
def pay (k : Nat) (s : Balance) (a b : Nat) :=
  Nat.blt 0 k && Nat.ble (s.1+k*a) (s.2+k*b)
def covers (I R : Span) (p q r s t w : Balance) :=
  (Nat.ble R.1 I.1 || pay p.1 s R.1 I.2 || pay q.1 t R.1 I.2 || pay r.1 w R.1 I.2) &&
  (Nat.ble I.2 R.2 || pay p.2 s I.1 R.2 || pay q.2 t I.1 R.2 || pay r.2 w I.1 R.2)

def check (A R : Oct) (p q u v t : Balance) :=
  let x := xband A
  let y := yband A
  let m := plus A
  let d := minus A
  let xy := slack x y p q t
  let xm := slack x m v q t
  let ym := slack y m (rev v) p t
  let xd := slack x d u (rev q) (add t (offset (rev q)))
  let yd := slack y d u p (add t (offset p))
  let md := slack m d u v (add (add t t) (offset v))
  dead xy || dead (choose p q xm ym xd yd) ||
    (covers x (xband R) p v u xy xm xd &&
     covers y (yband R) q (rev v) u xy ym yd &&
     covers m (plus R) q p u xm ym md &&
     covers d (minus R) (rev q) p v xd yd md)

noncomputable section

def val (a : Balance) : ℝ := (a.1:ℝ) - a.2

private theorem vp (i : Int) : val (parts i) = (i:ℝ) := by
  have e : ((parts i).1:Int) - (parts i).2 = i := by
    cases i with
    | ofNat n => change (n:Int) - 0 = n; exact sub_zero _
    | negSucc n => change (0:Int) - n.succ = -(n.succ:Int); exact zero_sub _
  simpa only [val, Int.cast_sub, Int.cast_natCast] using
    congrArg (fun z : Int => (z:ℝ)) e

private theorem vr (p : Balance) : val (rev p) = -val p := by
  simp only [val,rev]; ring
private theorem va (p q : Balance) : val (add p q) = val p + val q := by
  simp only [val,add,Nat.cast_add]; ring
private theorem vo (p : Balance) : val (offset p) = val p * 3877084 := by
  simp only [val,offset,Nat.cast_mul,Nat.cast_ofNat]; ring
private theorem vn (p : Balance) : val (norm p) = val p := by
  simp only [val,norm]
  rcases le_total p.1 p.2 with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]; ring
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]; ring

private theorem pick {P : Balance → Prop} {p q a b c d : Balance}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) : P (choose p q a b c d) := by
  dsimp only [choose]
  split <;> split <;> assumption

private theorem lower_le {I J : Span} {x y : ℝ}
    (hx : within I x) (hy : within J y) (p q : Balance) :
    val (lower I J p q) ≤ val p*x + val q*y := by
  simp only [lower,val,Nat.cast_add,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg p.1 : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg p.2 : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg q.1 : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg q.2 : (0:ℝ) ≤ _)]

private theorem threshold_le {p q u v : Balance} {B : Oct} {b : Tile} (H : Nat)
    (hu : val u = val p + val q) (hv : val v = val p - val q) (sb : B.holds b) :
    val (threshold B H p q u v) ≤ H + (val p*b.x + val q*b.y) := by
  obtain ⟨x,y,m,d⟩ := bands sb
  dsimp only [threshold]
  rw [va]
  refine add_le_add (by simp [val]) ?_
  unfold larger
  split
  · exact lower_le x y p q
  refine pick (P:=fun z => val z ≤ val p*b.x + val q*b.y) ?_ ?_ ?_ ?_
  · have i := lower_le x m v q
    rw [hv] at i
    linarith only [i]
  · have i := lower_le y m (rev v) p
    rw [vr,hv] at i
    linarith only [i]
  · have i := lower_le x d u (rev q)
    rw [hu,vr] at i
    simp only [va,vo]
    linarith only [i]
  · have i := lower_le y d u p
    rw [hu] at i
    simp only [va,vo,vr]
    linarith only [i]

private def Pays (I : Span) (x : ℝ) (p s : Balance) :=
  (p.1:ℝ)*(I.2-x) ≤ val s ∧ (p.2:ℝ)*(x-I.1) ≤ val s

private theorem budget {I J : Span} {x y : ℝ} {p q t : Balance}
    (hx : within I x) (hy : within J y) (h : val t ≤ val p*x + val q*y) :
    0 ≤ val (slack I J p q t) ∧ Pays I x p (slack I J p q t) ∧
    Pays J y q (slack I J p q t) := by
  simp only [Pays,slack,val,Nat.cast_mul,Nat.cast_add] at h ⊢
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  all_goals linarith only [h,
    mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg p.1 : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg p.2 : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg q.1 : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg q.2 : (0:ℝ) ≤ _)]

private theorem pay_le {k a b : Nat} {s : Balance} {z : ℝ} (h : (k:ℝ)*z ≤ val s)
    (pass : pay k s a b = true) : z ≤ (b:ℝ) - a := by
  simp only [pay,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at pass
  have pos : (0:ℝ) < k := by exact_mod_cast pass.1
  have c : (s.1:ℝ)+(k:ℝ)*a ≤ (s.2:ℝ)+(k:ℝ)*b := by exact_mod_cast pass.2
  apply le_of_mul_le_mul_left _ pos
  unfold val at h
  linarith only [h,c]

private theorem covered {I R : Span} {p q r s t w : Balance} {x : ℝ}
    (f : within I x) (a : Pays I x p s) (b : Pays I x q t) (c : Pays I x r w)
    (ok : covers I R p q r s t w = true) : within R x := by
  simp only [covers,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,or_assoc] at ok
  constructor
  · rcases ok.1 with u|u|u|u
    · exact (Nat.cast_le.mpr u).trans f.1
    · linarith only [pay_le a.1 u]
    · linarith only [pay_le b.1 u]
    · linarith only [pay_le c.1 u]
  · rcases ok.2 with u|u|u|u
    · exact f.2.trans (Nat.cast_le.mpr u)
    · linarith only [pay_le a.2 u]
    · linarith only [pay_le b.2 u]
    · linarith only [pay_le c.2 u]

private theorem live {s : Balance} (h : 0 ≤ val s) (t : dead s = true) : False := by
  have hlt : (s.1:ℝ) < s.2 := Nat.cast_lt.mpr (Nat.blt_eq.mp t)
  exact (not_lt_of_ge (sub_nonneg.mp h)) hlt

private theorem check_sound {p q u v t : Balance} {A R : Oct} {a : Tile}
    (hu : val u = val p + val q) (hv : val v = val p - val q) (sa : A.holds a)
    (h : val t ≤ val p*a.x + val q*a.y) (pass : check A R p q u v t = true) :
    R.holds a := by
  obtain ⟨x,y,m,d⟩ := bands sa
  have xy := budget x y h
  have xm := budget (p:=v) (q:=q) (t:=t) x m (by rw [hv]; linarith only [h])
  have ym := budget (p:=rev v) (q:=p) (t:=t) y m (by rw [vr,hv]; linarith only [h])
  have xd := budget (p:=u) (q:=rev q) (t:=add t (offset (rev q))) x d
    (by simp only [va,vo,vr,hu]; linarith only [h])
  have yd := budget (p:=u) (q:=p) (t:=add t (offset p)) y d
    (by rw [va,vo,hu]; linarith only [h])
  have md := budget (p:=u) (q:=v) (t:=add (add t t) (offset v)) m d
    (by simp only [va,vo,hu,hv]; linarith only [h])
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,and_assoc,or_assoc] at pass
  rcases pass with bad|bad|⟨hx,hy,hm,hd⟩
  · exact False.elim (live xy.1 bad)
  · exact False.elim (live (pick (P:=fun z => 0 ≤ val z) (p:=p) (q:=q)
      xm.1 ym.1 xd.1 yd.1) bad)
  exact put_of (X:=xband R) (Y:=yband R) (M:=plus R) (D:=minus R)
    (covered x xy.2.1 xm.2.1 xd.2.1 hx) (covered y xy.2.2 ym.2.1 yd.2.1 hy)
    (covered m xm.2.2 ym.2.2 md.2.1 hm) (covered d xd.2.2 yd.2.2 md.2.2 hd)

end
end Pressure

/-- A product comparison against an integral target is the exact threshold
    for the rounded endpoint. Empty intersections can also be witnessed by
    conflicting endpoint cuts, so keep the complete cut as a last resort. -/
def natProbe : Probe := fun A B R H x y =>
  let p := Pressure.parts x
  let q := Pressure.parts y
  let u := Pressure.norm (Pressure.add p q)
  let v := Pressure.norm (Pressure.add p (Pressure.rev q))
  Pressure.check A R p q u v (Pressure.threshold B H p q u v) ||
    R.restricts (clip A x y ((H:Int)-high B (-x) (-y)))

theorem natProbe_sound : ProbeSound natProbe := by
  intro A B R H x y a b _ _ _ _ sa sb pass sep
  simp only [natProbe,Bool.or_eq_true] at pass
  rcases pass with fast|cut
  · let p := Pressure.parts x
    let q := Pressure.parts y
    have hu : Pressure.val (Pressure.norm (Pressure.add p q)) =
        Pressure.val p + Pressure.val q := by rw [Pressure.vn,Pressure.va]
    have hv : Pressure.val (Pressure.norm (Pressure.add p (Pressure.rev q))) =
        Pressure.val p - Pressure.val q := by rw [Pressure.vn,Pressure.va,Pressure.vr,sub_eq_add_neg]
    refine Pressure.check_sound hu hv sa ?_ fast
    apply (Pressure.threshold_le H hu hv sb).trans
    simp only [p,q,Pressure.vp]
    linarith only [sep]
  · have bmax := high_bound sb (-x) (-y)
    have c := clip_of (p:=x) (q:=y) (h:=(H:Int)-high B (-x) (-y)) sa (by
      simp only [Int.cast_sub,Int.cast_natCast]
      simp only [Int.cast_neg] at bmax
      linarith only [sep,bmax])
    exact Oct.holds_of_tight c ((Oct.restricts_iff _ _).mp cut)

end S11.Tri
