import GridApex

/-! A line of mesh points on the nearest edge.
The two neighboring points cannot be missed on the same axis, or on
different axes. In the latter case the two misses force ab + h > (a+b)/2. -/
noncomputable section
namespace EquiGrid

theorem chord {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (r : a^2+b^2=1) :
    d ≤ a+b-a*b := by
  have s : 1 ≤ a+b := by nlinarith [mul_nonneg pa pb]
  have t : a+b ≤ 99/70 := by nlinarith [sq_nonneg (a-b)]
  have m := mul_nonneg (show 0 ≤ 99/70-(a+b) by linarith)
    (show 0 ≤ 99/70+(a+b)-2 by linarith)
  linarith only [m,r,dhi]

theorem same_axis {a b e : ℝ} (p : |a| ≤ 1) (z : |e| ≤ 1/2)
    (x : 0 ≤ b) (y : b ≤ 1)
    (l : 1/2 < |a*(-b)+e|) (r : 1/2 < |a*(1-b)+e|) : False := by
  rw [abs_le] at p z
  rw [lt_abs] at l r
  have q : 0 ≤ 1-b := by linarith
  rcases le_total 0 a with h|h
  · rcases l with l|l <;> rcases r with r|r <;>
      linarith [mul_nonneg x h, mul_nonneg q h]
  · rcases l with l|l <;> rcases r with r|r <;>
      linarith [mul_nonpos_of_nonneg_of_nonpos x h, mul_nonpos_of_nonneg_of_nonpos q h]

theorem cross_axis {a b e f : ℝ} (p : 0 ≤ a) (q' : 0 ≤ b)
    (r : a^2+b^2=1) (k : (a+b)/2 ≤ d-e)
    (l : 1/2 < a*f+b*e) (h : 1/2 < b*(1-f)+a*e) : False := by
  have i := mul_le_mul_of_nonneg_right l.le q'
  have j := mul_le_mul_of_nonneg_right h.le p
  have u := congrArg (·*e) r
  have t := chord p q' r
  rcases lt_or_eq_of_le p with w|w
  · linarith only [mul_lt_mul_of_pos_right h w,i,u,t,k]
  · have x : 0 < b := by nlinarith
    linarith only [mul_lt_mul_of_pos_right l x,j,u,t,k]

variable {A B C D : ℝ}

theorem near_axis (u : Dir A B) (e : A^2+C^2=1)
    {x y i : ℝ} (b : y ≤ 0) :
    |A*(i-x)+B*(0-y)| ≤ |A| *|i-(x+y/2)|+|C| *(-q*y) := by
  have r : Dir B A := by unfold Dir at *; linarith
  rw [show A*(i-x)+B*(0-y)=A*(i-(x+y/2))+(B-A/2)*(-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,offset_abs r e,abs_of_nonneg (show 0 ≤ -y by linarith)]
  exact le_of_eq (by ring)

theorem same_miss (u : Dir A B) (e : A^2+C^2=1)
    {x y i : ℝ} (b : y ≤ 0) (g : half A C ≤ d+q*y)
    (l : i ≤ x+y/2) (r : x+y/2 ≤ i+1)
    (f : 1/2 < |A*(i-x)+B*(0-y)|) (h : 1/2 < |A*(i+1-x)+B*(0-y)|) :
    False := by
  refine same_axis (a:=A) (b:=x+y/2-i) (e:=(B-A/2)*(-y)) (comp e) ?_
    (by linarith) (by linarith) ?_ ?_
  · have v : Dir B A := by unfold Dir at *; linarith
    rw [abs_mul,offset_abs v e,abs_of_nonneg (show 0 ≤ -y by linarith)]
    linarith only [mul_le_mul_of_nonneg_right (comp (by linarith : C^2+A^2=1))
      (show 0 ≤ -q*y by exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr qpos.le) b),
      halflo e,g,dhi]
  · convert f using 2
    ring
  · convert h using 2
    ring

theorem two_marks (s : Frame A B C D)
    {x y i : ℝ} (b : y ≤ 0) (g : half A C ≤ d+q*y)
    (l : i ≤ x+y/2) (r : x+y/2 ≤ i+1) :
    At A B C D x y i 0 ∨ At A B C D x y (i+1) 0 := by
  have e := s.l
  have e' : C^2+A^2=1 := by linarith
  have u := near_axis s.u e (x:=x) (i:=i) b
  have v := near_axis s.v e' (x:=x) (i:=i) b
  have p := near_axis s.u e (x:=x) (i:=i+1) b
  have q' := near_axis s.v e' (x:=x) (i:=i+1) b
  rw [abs_of_nonpos (show i-(x+y/2) ≤ 0 by linarith)] at u v
  rw [abs_of_nonneg (show 0 ≤ i+1-(x+y/2) by linarith)] at p q'
  have a : |A|^2+|C|^2=1 := by rw [sq_abs,sq_abs,e]
  have a' : |C|^2+|A|^2=1 := by rw [sq_abs,sq_abs,e']
  have g' : half C A ≤ d+q*y := by simpa [half,add_comm] using g
  by_contra z
  simp only [At,not_or,not_and_or,not_le] at z
  rcases z with ⟨f|f,h|h⟩
  · exact same_miss s.u e b g l r f h
  · unfold half at g
    exact cross_axis (e:=-q*y) (f:=x+y/2-i) (abs_nonneg A) (abs_nonneg C)
      a (by linarith only [g]) (by linarith only [f,u]) (by linarith only [h,q'])
  · unfold half at g'
    exact cross_axis (e:=-q*y) (f:=x+y/2-i) (abs_nonneg C) (abs_nonneg A)
      a' (by linarith only [g']) (by linarith only [f,v]) (by linarith only [h,p])
  · exact same_miss s.v e' b g' l r f h

end EquiGrid
