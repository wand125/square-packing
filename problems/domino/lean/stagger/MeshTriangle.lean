import MeshBase

/-! Strict three-vertex capture. Follows the argument used in
EquiGrid.GridMesh with strict widths, after Friedman's DS7 Lemma 3. -/
noncomputable section
namespace Stagger

def Row (u v w : ℝ) := |u-v| < 1 ∧ |u-w| < 1 ∧ |v-w| < 1

theorem sign_row {x y z : ℝ} (h : Row x y z) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ -(1/2) < s*x ∧ -(1/2) < s*y ∧ -(1/2) < s*z := by
  by_cases ok : -(1/2) < x ∧ -(1/2) < y ∧ -(1/2) < z
  · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using ok⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  simp only [Row,abs_lt] at h
  by_contra! bad
  apply ok
  rcases h with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
  by_cases h1 : -1*x ≤ -(1/2)
  · exact ⟨by linarith,by linarith,by linarith⟩
  by_cases h2 : -1*y ≤ -(1/2)
  · exact ⟨by linarith,by linarith,by linarith⟩
  have h3 := bad (by linarith) (by linarith)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem miss_sum {s t u v : ℝ} (hs : s=1 ∨ s = -1) (ht : t=1 ∨ t = -1)
    (a : -(1/2) < s*u) (b : -(1/2) < t*v)
    (bad : ¬ (|u| < 1/2 ∧ |v| < 1/2)) : 0 < s*u+t*v := by
  by_contra! h
  apply bad
  rw [abs_lt,abs_lt]
  constructor
  · rcases hs with rfl|rfl <;> constructor <;> linarith
  · rcases ht with rfl|rfl <;> constructor <;> linarith

theorem three {a b c x y z u v w : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (sm : 0 < a+b+c)
    (h : Row x y z) (k : Row u v w) (r : a*x+b*y+c*z=0) (d : a*u+b*v+c*w=0) :
    (|x| < 1/2 ∧ |u| < 1/2) ∨ (|y| < 1/2 ∧ |v| < 1/2) ∨ (|z| < 1/2 ∧ |w| < 1/2) := by
  obtain ⟨s,hs,f,g,i⟩ := sign_row h
  obtain ⟨t,ht,j,l,m⟩ := sign_row k
  by_contra hh
  obtain ⟨p,q,r'⟩ := (show ¬(|x| < 1/2 ∧ |u| < 1/2) ∧ ¬(|y| < 1/2 ∧ |v| < 1/2) ∧
      ¬(|z| < 1/2 ∧ |w| < 1/2) from by simpa only [not_or] using hh)
  have h1 := miss_sum hs ht f j p
  have h2 := miss_sum hs ht g l q
  have h3 := miss_sum hs ht i m r'
  have a1 := mul_nonneg pa h1.le
  have a2 := mul_nonneg pb h2.le
  have a3 := mul_nonneg pc h3.le
  have eq := congrArg (fun x : ℝ => s*x) r
  have eq' := congrArg (fun x : ℝ => t*x) d
  have any : 0 < a ∨ 0 < b ∨ 0 < c := by by_contra! h; linarith
  rcases any with e|e|e
  · linarith only [eq,eq',a2,a3,mul_pos e h1]
  · linarith only [eq,eq',a1,a3,mul_pos e h2]
  · linarith only [eq,eq',a1,a2,mul_pos e h3]

theorem pairs {c s u v x y : ℝ} (e : c^2+s^2=1) (g : (u-x)^2 + (v-y)^2 < 1) :
    |c*u+s*v-(c*x+s*y)| < 1 := by
  have r : (c*u+s*v-(c*x+s*y))^2 + (s*(u-x)-c*(v-y))^2=(u-x)^2 + (v-y)^2 := by
    linear_combination ((u-x)^2+(v-y)^2)*e
  rw [abs_lt]
  constructor <;> nlinarith only [r,g,sq_nonneg (s*(u-x)-c*(v-y))]

theorem triangle {c s a b m u v x y l r : ℝ}
    (unit : c^2+s^2=1) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ m) (sm : 0 < a+b+m)
    (i : (u-x)^2+(v-y)^2 < 1) (j : (u-l)^2+(v-r)^2 < 1)
    (k : (x-l)^2+(y-r)^2 < 1) (h : a*u+b*x+m*l=0) (g : a*v+b*y+m*r=0) :
    Hit c s u v ∨ Hit c s x y ∨ Hit c s l r := by
  have e : (-s)^2+c^2=1 := by linarith
  unfold Hit
  apply three pa pb pc sm
  · exact ⟨pairs unit i,pairs unit j,pairs unit k⟩
  · exact ⟨pairs e i,pairs e j,pairs e k⟩
  · linear_combination c*h + s*g
  · linear_combination -s*h + c*g

variable {c s p f u : ℝ}

theorem trio_below (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p<1)
    (f1 : f ≤ 1/2) (u0 : 0 ≤ u) (loc : u ≤ 2*q*f) :
    Hit c s (p*f) (-u) ∨ Hit c s (p*(f-1)) (-u) ∨ Hit c s (p*(f-1/2)) (q-u) := by
  have ps : p^2 < 1 := by nlinarith
  apply triangle (a := 2*q-2*q*f-u) (b:=2*q*f-u) (m:=2*u) unit
  · linarith [mul_le_mul_of_nonneg_left f1 qpos.le]
  · linarith
  · linarith
  · linarith [qpos]
  · convert ps using 1
    ring
  · convert (show (p/2)^2+q^2 < 1 by linarith only [ps,qsq]) using 1
    ring
  · convert (show (p/2)^2+q^2 < 1 by linarith only [ps,qsq]) using 1
    ring
  · ring
  · ring

theorem trio_above (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p<1)
    (f0 : 0 ≤ f) (u1 : u ≤ q) (loc : 2*q*f ≤ u) :
    Hit c s (p*f) (-u) ∨ Hit c s (p*(f-1/2)) (q-u) ∨ Hit c s (p*(f+1/2)) (q-u) := by
  have ps : p^2 < 1 := by nlinarith
  apply triangle (a := 2*q-2*u) (b:=u+2*q*f) (m:=u-2*q*f) unit
  · linarith
  · linarith [mul_nonneg qpos.le f0]
  · linarith
  · linarith [qpos]
  · convert (show (p/2)^2+q^2 < 1 by linarith only [ps,qsq]) using 1
    ring
  · convert (show (p/2)^2+q^2 < 1 by linarith only [ps,qsq]) using 1
    ring
  · convert ps using 1
    ring
  · ring
  · ring
end Stagger
