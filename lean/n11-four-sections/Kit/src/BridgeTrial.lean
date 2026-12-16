import GeoFinish
import BridgeSymm

noncomputable section
namespace S11.Trial.Bridge
open Tn5 Domino Domino.Eleven

def cx (A : Sq) : ℝ := if A.s < 0 then -A.s else A.c
def sy (A : Sq) : ℝ := if A.s < 0 then A.c else A.s
def item (A : Sq) : Tile := ⟨1000000*A.x,1000000*A.y,sy A/(1+cx A)⟩

variable {A B : Sq}

theorem cxsy (a : A.Unit) :
    0 ≤ cx A ∧ 0 ≤ sy A ∧ cx A ^ 2 + sy A ^ 2 = 1 ∧ cx A + sy A = 2*A.h := by
  have t := a.c_pos
  have v := a.1
  by_cases g : A.s<0
  · simp only [cx,sy,g,if_true,neg_sq,Sq.h,abs_of_neg g]
    exact ⟨by linarith,t.le,by linarith,by linarith⟩
  simp only [cx,sy,g,if_false,Sq.h,abs_of_nonneg (le_of_not_gt g)]
  exact ⟨t.le,le_of_not_gt g,v,by ring⟩

theorem prange (a : A.Unit) : 0 ≤ (item A).p ∧ (item A).p ≤ 1 := by
  obtain ⟨p,q,e,_⟩ := cxsy a
  simp only [item]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem cs (a : A.Unit) : (item A).c=cx A ∧ (item A).s=sy A := by
  obtain ⟨p,q,e,_⟩ := cxsy a
  have v : 1+(sy A/(1+cx A))*(sy A/(1+cx A)) = 2/(1+cx A) := by
    field_simp
    linarith
  simp only [Tile.c,Tile.s,item,v]
  constructor <;> field_simp
  linarith

theorem ori (a : A.Unit) :
    ((item A).c=A.c ∧ (item A).s=A.s) ∨ ((item A).c= -A.s ∧ (item A).s=A.c) := by
  rw [(cs a).1,(cs a).2]
  unfold cx sy
  split <;> simp

theorem size (a : A.Unit) :
    Arc.lin (item A).p 500000 500000 = 1000000*A.h := by
  change (item A).c*500000 + (item A).s*500000 = _
  rw [(cs a).1,(cs a).2]
  linarith only [(cxsy a).2.2.2]

theorem packed {S : Fin 11 → Sq} (h : Family Mark.cap Mark.cap S) (i : Fin 11) :
    Init.Fence (item (S i)) := by
  unfold Init.Fence
  rw [size (h.unit i)]
  obtain ⟨a,b,c,d⟩ := h.inside i
  simp only [item,Init.cap,Nat.cast_ofNat]
  unfold Mark.cap at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

open Mark (Label)

def key (z : Label) : Nat := 4*z.1.val+z.2.val

def CoverPoint (a : Tile) (x y : Nat) :=
  |Arc.lin a.p (x-a.x) (y-a.y)| ≤ 500000 ∧ |Arc.lin a.p (y-a.y) (a.x-x)| ≤ 500000

theorem point_range {a : Tile} {x y : Nat} (p : CoverPoint a x y) :
    (x:ℝ) ≤ a.x+707107 ∧ a.x ≤ x+707107 ∧ (y:ℝ) ≤ a.y+707107 ∧ a.y ≤ y+707107 := by
  have l : ∀ X : ℝ, |X| ≤ 500000 → X^2 ≤ 500000^2 := fun _ h =>
    by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  let X := (x:ℝ)-a.x
  let Y := (y:ℝ)-a.y
  have t : X^2+Y^2 ≤ 500000^2+500000^2 := by
    calc
      _ = (Arc.C a.p^2+Arc.S a.p^2)*(X^2+Y^2) := by rw [Arc.sq,one_mul]
      _ = Arc.lin a.p X Y ^2 + Arc.lin a.p Y (a.x-x)^2 := by
        unfold Arc.lin X
        ring
      _ ≤ _ := add_le_add (l _ p.1) (l _ p.2)
  unfold X Y at t
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg ((x:ℝ)-a.x),sq_nonneg ((y:ℝ)-a.y)]

end S11.Trial.Bridge

namespace S11.Trial.Bridge
open Tn5 Domino
variable {A B : Sq} {u v : ℝ}

theorem span_tile (b : B.Unit) (x y : ℝ) :
    2*B.w x y = |x*(item B).c+y*(item B).s| + |x*(item B).s-y*(item B).c| := by
  rw [Sq.w,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  rcases ori b with ⟨g,h⟩|⟨g,h⟩
  · rw [g,h,show x*B.s-y*B.c = -(B.c*y-B.s*x) by ring,abs_neg,
        show x*B.c+y*B.s=B.c*x+B.s*y by ring]
  rw [g,h,show x * -B.s+y*B.c=B.c*y-B.s*x by ring,
      show x*B.c-y * -B.s=B.c*x+B.s*y by ring,add_comm]

theorem axis_tile (a : A.Unit) (g : A.Axis u v) :
    (u=(item A).c ∧ v=(item A).s) ∨ (u= -(item A).s ∧ v=(item A).c) ∨
    (u= -(item A).c ∧ v= -(item A).s) ∨ (u=(item A).s ∧ v= -(item A).c) := by
  rcases ori a with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
  · exact g
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem width_turn (B : Sq) (x y : ℝ) : B.w (-y) x = B.w x y := w_turn 0 x y B

theorem axes_of (a : A.Unit) (b : B.Unit) (g : A.Axis u v) (p : Along A B u v) :
    onAxes (item A) (item B) := by
  have e := ((add_le_add_left (a.w_lo (g.norm a)) (B.w u v)).trans p)
  have r := span_tile b (item A).c (item A).s
  dsimp only [onAxes]
  change _ ≤ |(item A).c*(1000000*A.x-1000000*B.x)+(item A).s*(1000000*A.y-1000000*B.y)| ∨
      _ ≤ |(item A).c*(1000000*A.y-1000000*B.y)-(item A).s*(1000000*A.x-1000000*B.x)|
  rcases axis_tile a g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    apply le_trans _ (neg_le_abs _)
    linarith only [e,r]
  · right
    rw [width_turn] at e
    apply le_trans _ (neg_le_abs _)
    linarith only [e,r]
  · left
    rw [Sq.w_neg] at e
    apply le_trans _ (le_abs_self _)
    linarith only [e,r]
  right
  rw [←neg_neg (item A).s,Sq.w_neg,width_turn] at e
  apply le_trans _ (le_abs_self _)
  linarith only [e,r]

theorem pair_of (a : A.Unit) (b : B.Unit) (g : Sep A B) :
    apart (item A) (item B) := by
  obtain ⟨u,v,t,p⟩ := g
  exact t.imp (fun z => axes_of a b z p) (fun z => axes_of b a z.neg p.rev)

open Tn5 Domino Domino.Eleven

def trial (S : Fin 11 → Sq) (v : Nat → Fin 11) : Nat → Tile := item ∘ S ∘ v

def pre : Fin 11 → Nat := ![1,2,3,4,0,7,9,11,5,10,6]

theorem pre_ok (i : Fin 11) : active 2 (pre i) ∧ Init.place (pre i)=i.val := by
  revert i
  unfold active
  decide

end S11.Trial.Bridge
