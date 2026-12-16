import ElevenNear

noncomputable section
namespace Domino.Eleven.Mark
open Tn5
abbrev Pt := ℝ × ℝ
def X (a : Sq) (p : Pt) := p.1-a.x
def Y (a : Sq) (p : Pt) := p.2-a.y
def hit (a : Sq) (p : Pt) := a.Inn p.1 p.2
def short (p q : Pt) := (p.1-q.1)^2+(p.2-q.2)^2<1

variable {a : Sq} {p q r : Pt}

theorem length (a : Sq) (ha : a.Unit) (h : short p q) :
    |dx a p.1 p.2-dx a q.1 q.2| < 1 ∧ |dy a p.1 p.2-dy a q.1 q.2| < 1 := by
  let x:=dx a p.1 p.2-dx a q.1 q.2
  let y:=dy a p.1 p.2-dy a q.1 q.2
  have e : x^2+y^2=(p.1-q.1)^2+(p.2-q.2)^2 := by
    dsimp [x,y,dx,dy]
    linear_combination ((p.1-q.1)^2+(p.2-q.2)^2)*ha.1
  have g : x^2+y^2 < 1 := e.trans_lt h
  change |x| < 1 ∧ |y| < 1
  rw [abs_lt,abs_lt]
  exact ⟨by constructor <;> nlinarith, by constructor <;> nlinarith⟩

theorem chooseSide {x y z : ℝ} (i : |x-y| < 1) (j : |y-z| < 1)
    (k : |x-z| < 1) : ∃ e : ℝ, |e|=1 ∧ -(1/2)<e*x ∧ -(1/2)<e*y ∧ -(1/2)<e*z := by
  rw [abs_lt] at i j k
  by_cases g : -(1/2)<x ∧ -(1/2)<y ∧ -(1/2)<z
  · exact ⟨1,by norm_num,by simpa using g⟩
  refine ⟨-1,by norm_num,?_,?_,?_⟩ <;> by_contra! <;> exact g ⟨by linarith,by linarith,by linarith⟩

theorem outside {i j : ℝ} (u : |i|=1) (v : |j|=1)
    (h : ¬hit a p) (s : -(1/2) < i*dx a p.1 p.2) (t : -(1/2) < j*dy a p.1 p.2) :
    0 < (i*a.c-j*a.s)*X a p+(i*a.s+j*a.c)*Y a p := by
  have k : 0 < i*dx a p.1 p.2+j*dy a p.1 p.2 := by
    by_contra! e
    apply h
    change |dx a p.1 p.2| < 1/2 ∧ |dy a p.1 p.2| < 1/2
    rw [← one_mul |dx a p.1 p.2|, ← one_mul |dy a p.1 p.2|]
    rw [show (1:ℝ)*|dx a p.1 p.2| = |i*dx a p.1 p.2| by rw [abs_mul,u],
        show (1:ℝ)*|dy a p.1 p.2| = |j*dy a p.1 p.2| by rw [abs_mul,v],
        abs_lt,abs_lt]
    exact ⟨⟨s,by linarith⟩,t,by linarith⟩
  unfold dx dy at k
  unfold X Y
  linarith only [k]

theorem triangle (ha : a.Unit) (i : short p q) (j : short q r) (k : short p r)
    (hp : ¬hit a p) (hq : ¬hit a q) (hr : ¬hit a r) :
    ∃ u v : ℝ, 0 < u*X a p+v*Y a p ∧ 0 < u*X a q+v*Y a q ∧
      0 < u*X a r+v*Y a r := by
  obtain ⟨b,u,f,g,h⟩ := chooseSide (length a ha i).1 (length a ha j).1 (length a ha k).1
  obtain ⟨c,v,x,y,z⟩ := chooseSide (length a ha i).2 (length a ha j).2 (length a ha k).2
  exact ⟨b*a.c-c*a.s,b*a.s+c*a.c,outside u v hp f x,outside u v hq g y,outside u v hr h z⟩

def cap : ℝ := 3.877084
def diag : ℝ := 1.938542
def low : ℝ := 0.999
def rot (p : Pt) : Pt := (cap-p.2,p.1)
def C : Pt := (low,low)
theorem rot_four (p : Pt) : rot (rot (rot (rot p))) = p := by
  ext <;> simp [rot]

abbrev Label := Fin 3 × Fin 4
def turn (j : Fin 4) (p : Pt) := ![p,rot p,rot (rot p),rot (rot (rot p))] j
end Domino.Eleven.Mark
