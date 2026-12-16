import TriSpec
import Mathlib.Tactic.Linarith

namespace S11.Tri.Oct
open S11.Trial

def validB (A : Oct) :=
  Nat.ble A.l A.r && Nat.ble A.b A.u && Nat.ble A.pl A.pu && Nat.ble A.dl A.du

def bounded (A : Oct) :=
  Nat.ble A.l 3877084 && Nat.ble A.r 3877084 && Nat.ble A.b 3877084 && Nat.ble A.u 3877084 &&
  Nat.ble A.pl 7754168 && Nat.ble A.pu 7754168 && Nat.ble A.dl 7754168 && Nat.ble A.du 7754168

def restricts (A R : Oct) :=
  !R.validB || (Nat.ble A.l R.l && Nat.ble R.r A.r && Nat.ble A.b R.b && Nat.ble R.u A.u &&
    Nat.ble A.pl R.pl && Nat.ble R.pu A.pu && Nat.ble A.dl R.dl && Nat.ble R.du A.du)

def meet (A B : Oct) : Oct :=
  ⟨max A.l B.l, min A.r B.r, max A.b B.b, min A.u B.u,
   max A.pl B.pl, min A.pu B.pu, max A.dl B.dl, min A.du B.du⟩

def join (A B : Oct) : Oct :=
  ⟨min A.l B.l, max A.r B.r, min A.b B.b, max A.u B.u,
   min A.pl B.pl, max A.pu B.pu, min A.dl B.dl, max A.du B.du⟩

def rectify (A : Box) : Oct :=
  ⟨A.l,A.r,A.b,A.u,A.l+A.b,A.r+A.u,A.l+3877084-A.u,A.r+3877084-A.b⟩

theorem valid_iff (A : Oct) : A.validB = true ↔ A.valid := by
  simp only [validB,valid,Bool.and_eq_true,Nat.ble_eq,and_assoc]
theorem bounded_iff (A : Oct) : A.bounded = true ↔ A.bound := by
  simp only [bounded,bound,Bool.and_eq_true,Nat.ble_eq,and_assoc]
theorem restricts_iff (A R : Oct) : A.restricts R = true ↔ A.tight R := by
  simp only [restricts,tight,subset,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,
    Nat.ble_eq,and_assoc,←valid_iff]
  rw [Bool.eq_false_iff]
variable {a : Tile} {A B : Oct}

theorem holds_valid (h : A.holds a) : A.valid :=
  ⟨Nat.cast_le.mp (h.1.1.trans h.1.2.1),Nat.cast_le.mp (h.1.2.2.1.trans h.1.2.2.2),
    Nat.cast_le.mp (h.2.1.trans h.2.2.1),Nat.cast_le.mp (h.2.2.2.1.trans h.2.2.2.2)⟩

theorem holds_of_tight (b : B.holds a) (h : A.tight B) : A.holds a := by
  obtain ⟨l,r,d,u,m,M,f,F⟩ := h.resolve_left (fun e => e (holds_valid b))
  obtain ⟨⟨x,X,y,Y⟩,s,S,v,V⟩ := b
  exact ⟨⟨(Nat.cast_le.mpr l).trans x,X.trans (Nat.cast_le.mpr r),
    (Nat.cast_le.mpr d).trans y,Y.trans (Nat.cast_le.mpr u)⟩,
    (Nat.cast_le.mpr m).trans s,S.trans (Nat.cast_le.mpr M),
    (Nat.cast_le.mpr f).trans v,V.trans (Nat.cast_le.mpr F)⟩

theorem meet_of (h : A.holds a) (g : B.holds a) : (A.meet B).holds a := by
  obtain ⟨⟨x,X,y,Y⟩,p,P,d,D⟩ := h
  obtain ⟨⟨t,T,u,U⟩,q,Q,e,E⟩ := g
  simp only [meet,holds,rect,Box.holds,Nat.cast_max,Nat.cast_min]
  exact ⟨⟨max_le x t,le_min X T,max_le y u,le_min Y U⟩,
    max_le p q,le_min P Q,max_le d e,le_min D E⟩

theorem rectify_of {b : Box} (z : b.bound) (h : b.holds a) : (rectify b).holds a := by
  have d : b.u ≤ b.l+3877084 := z.2.2.2.trans (Nat.le_add_left _ _)
  have e : b.b ≤ b.r+3877084 := z.2.2.1.trans (Nat.le_add_left _ _)
  refine ⟨h,?_⟩
  rcases h with ⟨x,X,y,Y⟩
  simp only [rectify,Nat.cast_sub d,Nat.cast_sub e,Nat.cast_add,Nat.cast_ofNat]
  exact ⟨add_le_add x y,add_le_add X Y,by linarith only [x,Y],by linarith only [X,y]⟩

end S11.Tri.Oct
