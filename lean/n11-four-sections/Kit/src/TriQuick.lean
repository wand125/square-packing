import GeoTurns
import TriSpec

namespace S11.Tri
open S11.Trial S11.Trial.Arc

def first (f : Probe) (A B R : Oct) (H u v w z : Nat) :=
  Nat.blt (u*A.r+v*B.r+w*A.u+z*B.u) (H+u*B.l+v*A.l+w*B.b+z*A.b) ||
    f A B R H ((u:Int)-v) ((w:Int)-z)

theorem first_sound {f : Probe} (ok : ProbeSound f)
    {A B R : Oct} {H u v w z : Nat} {a b : Tile}
    (ha : A.bound) (hb : B.bound) (hr : R.bound) (sr : A.tight R)
    (sa : A.holds a) (sb : B.holds b) (pass : first f A B R H u v w z = true)
    (e : (H:ℝ) ≤ ((u:ℝ)-v)*(a.x-b.x)+((w:ℝ)-z)*(a.y-b.y)) : R.holds a := by
  rw [first,Bool.or_eq_true] at pass
  rcases pass with dis|run
  · -- Without a strict gap the branch below cannot discard the boxes.
    have impossible : ((u*A.r+v*B.r+w*A.u+z*B.u : Nat):ℝ) <
        ((H+u*B.l+v*A.l+w*B.b+z*A.b : Nat):ℝ) := Nat.cast_lt.mpr (Nat.blt_eq.mp dis)
    push_cast at impossible
    have upper (m : Nat) {x y : ℝ} {r l : Nat} (p : x ≤ r) (q : (l:ℝ) ≤ y) :=
      mul_le_mul_of_nonneg_left (sub_le_sub p q) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have aa := sa.1
    have bb := sb.1
    simp only [Oct.rect,Box.holds] at aa bb
    exfalso
    linarith only [impossible,e,upper u aa.2.1 bb.1,upper v bb.2.1 aa.1,
      upper w aa.2.2.2 bb.2.2.1,upper z bb.2.2.2 aa.2.2.1]
  apply ok ha hb hr sr sa sb run
  push_cast
  exact e

def qturns (f : Probe) (A B R : Oct) (n i l h g : Nat) (o : Bool) :=
  let run := first f A B R (height n i l h g o)
  let x := X n i
  let y := Y n i
  run x 0 y 0 && run 0 y x 0 && run 0 x 0 y && run y 0 0 x

def accelerated (f : Probe) : Test := fun n k l h A B R =>
  let o := Nat.ble l k && Nat.ble (k+1) h
  qturns f A B R n k l h 1 o && qturns f A B R n (k+1) l h 1 o &&
  qturns f A B R n l k (k+1) (h-l) o && qturns f A B R n h k (k+1) (h-l) o

theorem qturns_sound {f : Probe} (ok : ProbeSound f)
    {A B R : Oct} {n i l h g : Nat} {o : Bool} {a b : Tile}
    (ha : A.bound) (hb : B.bound) (hr : R.bound) (sr : A.tight R)
    (sa : A.holds a) (sb : B.holds b) (pass : qturns f A B R n i l h g o = true)
    (opt : options n i l h g o (a.x-b.x) (a.y-b.y)) : R.holds a := by
  simp only [qturns,Bool.and_eq_true,and_assoc] at pass
  obtain ⟨u,v,w,z⟩ := pass
  unfold options edge at opt
  rcases opt with e|e|e|e
  · apply first_sound ok ha hb hr sr sa sb u
    simp only [Nat.cast_zero]
    simpa only [sub_zero] using e
  · apply first_sound ok ha hb hr sr sa sb v
    simp only [Nat.cast_zero]
    linarith only [e]
  · apply first_sound ok ha hb hr sr sa sb w
    simp only [Nat.cast_zero]
    linarith only [e]
  · apply first_sound ok ha hb hr sr sa sb z
    simp only [Nat.cast_zero]
    linarith only [e]

theorem accelerated_sound {f : Probe} (ok : ProbeSound f) : PairSound (accelerated f) := by
  intro n k l h A B R a b hn _ k1 lh h1 ha hb hr sr ua ub sa sb apart run
  let over := Nat.ble l k && Nat.ble (k+1) h
  simp only [accelerated,Bool.and_eq_true] at run
  have out (e : over=false) : k+1≤l ∨ h≤k := by
    by_contra! bad
    have p : over=true := by simp only [over,Bool.and_eq_true,Nat.ble_eq]; omega
    exact Bool.noConfusion (p.symm.trans e)
  rcases apart with p|p
  · have o := selected hn (Nat.lt_succ_self k) k1 lh h1 out ua ub (axes_of p)
    rw [show k.succ-k=1 by omega] at o
    exact o.elim (qturns_sound ok ha hb hr sr sa sb run.1.1.1)
      (qturns_sound ok ha hb hr sr sa sb run.1.1.2)
  have bAxis : axes b.p a.p (a.x-b.x) (a.y-b.y) := by
    apply axes_flip
    rw [neg_sub,neg_sub]
    exact axes_of p
  have o := selected hn lh h1 (Nat.lt_succ_self k) k1 (fun e => (out e).symm) ub ua bAxis
  exact o.elim (qturns_sound ok ha hb hr sr sa sb run.1.2)
    (qturns_sound ok ha hb hr sr sa sb run.2)

end S11.Tri
