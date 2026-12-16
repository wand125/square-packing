import BridgeSymm
import Mathlib.Data.Set.Card

noncomputable section
namespace S11.Trial.Count
open Tn5 Domino Domino.Eleven
variable {A B : Sq}

theorem transfer (a : A.Unit) (b : B.Unit) (e : Square A = Square B) (u v : ℝ) :
    u*A.x+v*A.y+A.w u v ≤ u*B.x+v*B.y+B.w u v := by
  obtain ⟨x,y,i,h⟩ := support_min a (-u) (-v)
  have z := (mem_square b.1 (x,y)).mp (e ▸ (mem_square a.1 (x,y)).mpr i)
  have t := z.bound b u v
  rw [Sq.w_neg] at h
  dsimp only at t
  linarith only [t,h]

theorem equal_projection (a : A.Unit) (b : B.Unit) (e : Square A = Square B) (u v : ℝ) :
    u*A.x+v*A.y=u*B.x+v*B.y ∧ A.w u v=B.w u v := by
  have z := le_antisymm (transfer a b e u v) (transfer b a e.symm u v)
  have t := le_antisymm (transfer a b e (-u) (-v)) (transfer b a e.symm (-u) (-v))
  rw [Sq.w_neg,Sq.w_neg] at t
  constructor <;> linarith only [t,z]

/- Retain the actual closed sets in the model conversions from DomModel and WallModel. -/
open Tn5 Domino Domino.Eleven Independent101

abbrev Pieces := Fin 11 → Independent101.Tile
abbrev Layout := Set (Set (ℝ × ℝ))

def unnumbered (a : ℝ) (f : Pieces) : Layout := Set.range (fun i => Wheel.square a (f i))
def packings (a L : ℝ) : Set Layout :=
  {P | ∃ f : Pieces, Placed a L L f ∧ unnumbered a f=P}

variable {a : ℝ}

def zoom {a : ℝ} (ha : 0<a) (P : Layout) : Layout :=
  (fun T => (Homeomorph.smulOfNeZero a ha.ne') '' T) '' P

theorem zoom_num (ha : 0<a) (f : Pieces) :
    unnumbered a (Wheel.dilate a ∘ f)=zoom ha (unnumbered 1 f) := by
  unfold unnumbered zoom
  rw [← Set.range_comp]
  congr 1
  ext1 i
  simp only [Function.comp_apply]
  simpa only [mul_one] using Wheel.scale_square (a:=1) ha (f i)

theorem zoom_inj (ha : 0<a) : Function.Injective (zoom ha) :=
  Set.image_injective.mpr (Set.image_injective.mpr (Homeomorph.smulOfNeZero a ha.ne').injective)

end S11.Trial.Count

namespace S11.Trial.Count
open Tn5 Domino Domino.Eleven Bridge

variable {L : ℝ} {A : Sq}

theorem act_undo (L : ℝ) (k : Fin 4) (b : Bool) :
    ∃ j : Fin 4, ∀ A : Sq, act L j b (act L k b A)=A := by
  refine ⟨if b then k else ![(0:Fin 4),3,2,1] k,?_⟩
  intro A
  fin_cases k <;> cases b <;> simp [act,go,turn,Mark.sw]

theorem sign (d : Data) (i : Fin 11) : 0≤(d.pose i).s ∧ |(d.pose i).s| < (d.pose i).c := by
  fin_cases i <;> simp [Data.pose,Data.upright,Data.tilted,abs_lt] <;>
    (repeat' apply And.intro) <;> linarith only [d.rc.1,d.rs.1,d.rs.2]

theorem distinct (d : Data) (k : Fin 4) (b : Bool) (i : Fin 11) :
    |(act d.L k b (d.pose i)).s| < (act d.L k b (d.pose i)).c := by
  fin_cases k <;> cases b <;> simp [act,go,turn,Mark.sw] <;> exact (sign d i).2

abbrev Labels := Fin 4 × Bool

def applyTo (d : Data) (p : Labels) : Fin 11 → Sq := act d.L p.1 p.2 ∘ d.pose

def shapes (S : Fin 11 → Sq) : Set (Set (ℝ × ℝ)) := Set.range (Square ∘ S)

def eight (d : Data) (p : Labels) := shapes (applyTo d p)

theorem feasible (d : Data) (p : Labels) : Family d.L d.L (applyTo d p) :=
  fam_act d.family _ _

/- I contains the box centre strictly, in all eight frames, so the
    closed set of I is identifiable even after forgetting the labels. -/
set_option maxHeartbeats 1500000 in
theorem centre_I (d : Data) :
    d.L-(d.pose 7).y < (d.pose 7).x ∧ (d.pose 7).y < d.L-(d.pose 7).y ∧
    ∀ p, (applyTo d p 7).Inn (d.L/2) (d.L/2) := by
  obtain ⟨l,r,b,t⟩ := d.windows 7
  norm_num [show Data.panel 7 = ⟨1470,2910,1190,2630⟩ from rfl,Data.tick] at l r b t
  have w : (d.pose 7).h=d.W := (d.slope (d.u+d.c-d.s) (d.v-1)).1
  unfold Data.W at w
  refine ⟨?_,?_,?_⟩
  · linarith only [l,b,w,d.rc.1,d.rs.1,d.rL.2]
  · linarith only [t,w,d.rc.1,d.rs.1,d.rL.2]
  rintro ⟨k,b'⟩
  apply point28 ((feasible d (k,b')).unit 7)
  all_goals fin_cases k <;> cases b' <;> simp [applyTo,act,go,turn,Mark.sw,abs_le] <;>
    (repeat' apply And.intro) <;> linarith only [l,r,b,t,w,d.rc.1,d.rs.1,d.rL.2]

set_option maxHeartbeats 1300000 in
theorem unique_action {L : ℝ} {A : Sq} (x : L-A.y<A.x) (y : A.y<L-A.y)
    (k j : Fin 4) (b c : Bool)
    (u : (act L k b A).x=(act L j c A).x) (v : (act L k b A).y=(act L j c A).y) :
    (k,b)=(j,c) := by
  have sum (k : Fin 4) (b : Bool) :
      (act L k b A).x + (act L k b A).y = (go L k A).x + (go L k A).y := by
    cases b <;> simp [act,Mark.sw,add_comm]
  have t : (act L k b A).x + (act L k b A).y = (act L j c A).x + (act L j c A).y :=
    congrArg₂ (· + ·) u v
  rw [sum,sum] at t
  have h : k=j := by
    fin_cases k <;> fin_cases j <;> first | rfl | (simp [go,turn] at t; linarith only [t,x,y])
  subst j
  fin_cases k <;> cases b <;> cases c <;> first | rfl |
    (simp [act,go,turn,Mark.sw] at u; linarith only [u,x,y])

theorem eight_unique (d : Data) : Function.Injective (eight d) := by
  rintro ⟨k,b⟩ ⟨j,c⟩ e
  have z : Square (applyTo d (k,b) 7) ∈ eight d (k,b) := ⟨7,rfl⟩
  rw [e] at z
  obtain ⟨i,g⟩ := z
  have u := (feasible d (k,b)).unit 7
  have v := (feasible d (j,c)).unit i
  obtain ⟨x,y,t⟩ := centre_I d
  change Square (applyTo d (j,c) i) = Square (applyTo d (k,b) 7) at g
  have h : i=7 := by
    by_contra ne
    have q := (mem_interior u.1 (d.L/2,d.L/2)).mpr (t (k,b))
    rw [←g] at q
    exact ((feasible d (j,c)).sep i 7 ne).out v ((feasible d (j,c)).unit 7)
      ((mem_interior v.1 _).mp q).has (t (j,c))
  subst i
  apply unique_action x y
  · simpa [applyTo] using (equal_projection u v g.symm 1 0).1
  simpa [applyTo] using (equal_projection u v g.symm 0 1).1

end S11.Trial.Count

namespace S11.Trial.Count
open Tn5 Domino Domino.Eleven Independent101 Bridge
variable {d : Data} {L a : ℝ} {S : Fin 11 → Sq}

theorem zoom_all (ha : 0<a) (L : ℝ) :
    packings a (a*L)=zoom ha '' (packings 1 L) := by
  ext P
  constructor
  · rintro ⟨f,h,rfl⟩
    have t := Domino.Placed.dilate h (inv_pos.mpr ha)
    rw [inv_mul_cancel₀ ha.ne',←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at t
    refine ⟨_,⟨_,t,rfl⟩,?_⟩
    rw [←zoom_num]
    have e : Wheel.dilate a ∘ (Wheel.dilate a⁻¹ ∘ f) = f := by
      funext i
      simp only [Function.comp_apply,Wheel.dilate,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    rw [e]
  rintro ⟨_,⟨f,h,rfl⟩,rfl⟩
  exact ⟨_,by simpa only [mul_one] using Domino.Placed.dilate h ha,zoom_num ha f⟩

end S11.Trial.Count
