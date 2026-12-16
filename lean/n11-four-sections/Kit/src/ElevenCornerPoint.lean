import ElevenCornerAxis

noncomputable section
namespace Domino.Eleven.Corner
open Tn5

variable {a b : Sq} {d : Data} {S : Fin 11 → Sq}

/-- The midpoint towards the upper right belongs to the neighbouring
    closed disk. Its exclusion from E sharpens the wall bound for D and F. -/
theorem edge {a b : Sq} {l u L P Q : ℝ} (ha : a.Unit) (k : Flat b)
    (s : Sep a b) (wall : u+b.h≤L) (p : a.Has P Q)
    (z : |P-b.x| ≤ u-l-1/2 ∧ |Q-b.y| ≤ u-l-1/2) :
    l ≤ L-1.5 ∧ (l=L-1.5 → u=L-1/2 ∧ b.s=0) := by
  obtain ⟨gap,tight⟩ := exterior k.unit (s.out ha k.unit p) z.1 z.2
  refine ⟨by linarith only [wall,gap],fun e => ?_⟩
  have t := tight (by linarith only [e,wall])
  exact ⟨by linarith only [e,t,gap,wall],abs_eq_zero.mp
    (le_antisymm (by linarith only [t,k.rise]) (abs_nonneg _))⟩

/-- Four orientations of the frame. A rotation of coordinates does not
    change the disjunction of the four signed projections. -/
def ray (a b : Sq) (x y : ℝ) : Prop :=
  let u := b.x-a.x
  let v := b.y-a.y
  (x=u ∧ y=v) ∨ (x=v ∧ y= -u) ∨ (x= -u ∧ y= -v) ∨ (x= -v ∧ y=u)

variable {x y X Y p : ℝ}

private theorem rotate (f : four a x y p) : four a y (-x) p := by
  rcases f with z|z|z|z
  · exact Or.inr (Or.inr (Or.inr (by linarith only [z])))
  · exact Or.inl (by linarith only [z])
  · exact Or.inr (Or.inl (by linarith only [z]))
  · exact Or.inr (Or.inr (Or.inl (by linarith only [z])))

private theorem turn (f : four a (b.x-a.x) (b.y-a.y) p) (r : ray a b x y) :
    four a x y p := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f
  · exact rotate f
  · exact rotate (rotate f)
  · simpa only [neg_neg] using rotate (rotate (rotate f))

theorem unique (h : Slant a) (k : Flat b)
    (f : four a (b.x-a.x) (b.y-a.y) (price a b)) (r : ray a b x y)
    (x0 : 0 ≤ x) (x1 : x ≤ 1.2) (y0 : 0 ≤ y) (y1 : y ≤ 1.2) :
    price a b ≤ a.c*x+a.s*y := by
  have pos : 0 ≤ a.s := by linarith only [h.sl]
  have pa := price_lo h k
  have cx := mul_nonneg h.unit.c_pos.le x0
  have cy := mul_nonneg h.unit.c_pos.le y0
  have sx := mul_nonneg pos x0
  have sy := mul_nonneg pos y0
  have c := mul_le_mul h.ch y1 y0 (by norm_num : (0:ℝ) ≤ 0.83)
  have s := mul_le_mul (h.sc.trans h.ch) x1 x0 (by norm_num : (0:ℝ) ≤ 0.83)
  rcases turn f r with z|z|z|z
  · exact z
  · linarith only [z,c,sx,pa]
  · linarith only [z,cx,sy,pa]
  · linarith only [z,cy,s,pa]

/-- Six rows describe all the mixed contacts. The virtual centre of C keeps
    its own y-coordinate, which is pinned later by the pressure inequality. -/
structure Site where
  a : Fin 11
  b : Fin 11
  quarter : Nat
  X : ℝ
  Y : ℝ
  p : ℝ

def table (d : Data) (S : Fin 11 → Sq) : Nat → Site
  | 0 => ⟨6,0,1,1/2,d.L-1/2,dy (S 6) 1 (d.L-1)⟩
  | 1 => ⟨6,3,0,d.L-3/2,d.L-1/2,dx (S 6) (d.L-2) (d.L-1)⟩
  | 2 => ⟨9,1,2,1/2,1/2,-dx (S 9) 1 1⟩
  | 3 => ⟨7,5,0,d.L-1/2,d.L-3/2,dx (S 7) (d.L-1) (d.L-2)⟩
  | 4 => ⟨7,2,3,d.L-1/2,(S 2).y,-dy (S 7) (d.L-1) ((S 2).y+1/2)⟩
  | _ => ⟨10,2,0,d.L-1/2,(S 2).y,dx (S 10) (d.L-1) ((S 2).y-1/2)⟩

def view (i : Nat) (x y : ℝ) : ℝ × ℝ :=
  match i with
  | 0 => (x,y)
  | 1 => (y,-x)
  | 2 => (-x,-y)
  | _ => (-y,x)

abbrev Stamped (S : Fin 11 → Sq) (r : Site) :=
  1/2 ≤ r.p ∧ (r.p=1/2 → S r.b = Data.upright r.X r.Y)

def Bounds (S : Fin 11 → Sq) (r : Site) (m : ℝ) :=
  let a := S r.a
  let b := S r.b
  let v := view r.quarter (b.x-a.x) (b.y-a.y)
  let w := view r.quarter (r.X-a.x) (r.Y-a.y)
  0 ≤ v.1 ∧ v.1 ≤ m ∧ 0 ≤ v.2 ∧ v.2 ≤ m ∧
  v.1 ≤ w.1 ∧ v.2 ≤ w.2 ∧ b.h-1/2 ≤ (w.1-v.1)+(w.2-v.2) ∧
  a.c*w.1+a.s*w.2 = (a.c+a.s)/2+r.p

private theorem view_inj {n : Nat} {x y u v : ℝ}
    (h : view n x y=view n u v) : x=u ∧ y=v := by
  rcases n with _|(_|(_|n)) <;> simp [view] at h <;> tauto

theorem charge {m : ℝ} (r : Site) (h : Slant (S r.a)) (k : Flat (S r.b))
    (test : |(S r.b).x-(S r.a).x| ≤ m → |(S r.b).y-(S r.a).y| ≤ m →
      four (S r.a) ((S r.b).x-(S r.a).x) ((S r.b).y-(S r.a).y) (price (S r.a) (S r.b)))
    (upper : m ≤ 1.2) (box : Bounds S r m) : Stamped S r := by
  let a := S r.a
  let b := S r.b
  let v := view r.quarter (b.x-a.x) (b.y-a.y)
  let w := view r.quarter (r.X-a.x) (r.Y-a.y)
  have rot : ray a b v.1 v.2 := by
    dsimp only [v]
    generalize r.quarter = n
    rcases n with _|(_|(_|j)) <;> simp [view,ray]
  obtain ⟨x0,x1,y0,y1,xl,yl,wall,expr⟩ := box
  have z : |b.x-a.x| ≤ m ∧ |b.y-a.y| ≤ m := by
    rcases rot with ⟨u,t⟩|⟨u,t⟩|⟨u,t⟩|⟨u,t⟩ <;>
      simp only [abs_le] <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [x0,x1,y0,y1,u,t]
  have px := unique h k (test z.1 z.2) rot x0 (x1.trans upper) y0 (y1.trans upper)
  have pos : 0 ≤ a.s := by linarith only [h.sl]
  have loss := lost h k
  rw [Sq.h,abs_of_nonneg pos] at loss
  have cost : 1/2+0.08*|b.s|+0.05*((w.1-v.1)+(w.2-v.2)) ≤ r.p := by
    linarith only [px,expr,loss,k.rise,wall,abs_nonneg b.s,
      mul_le_mul_of_nonneg_right (h.sl.trans h.sc) (sub_nonneg.mpr xl),
      mul_le_mul_of_nonneg_right h.sl (sub_nonneg.mpr yl)]
  refine ⟨by linarith only [cost,xl,yl,abs_nonneg b.s],fun e => ?_⟩
  have hs : b.s=0 := abs_eq_zero.mp (by linarith only [cost,e,xl,yl,abs_nonneg b.s])
  have hv : v=w := Prod.ext (by linarith only [cost,e,xl,yl,abs_nonneg b.s])
    (by linarith only [cost,e,xl,yl,abs_nonneg b.s])
  dsimp only [v,w] at hv
  obtain ⟨hx,hy⟩ := view_inj hv
  exact same_pose k.unit (by linarith only [hx]) (by linarith only [hy]) hs

end Domino.Eleven.Corner
