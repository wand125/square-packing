import GridSquare

/-! Transfer to ordinary Cartesian coordinates. -/
noncomputable section
namespace EquiGrid

def length (n : ℕ) := (n:ℝ)+4*q*d
def point (r : ℝ) (i j : ℕ) : ℝ × ℝ :=
  (r*(2*q*d+i+j/2), r*(d+q*j))

theorem width (n : ℕ) : q*length n=q*n+3*d := by
  unfold length
  linear_combination 4*d*qq

theorem length_pos (n : ℕ) : 0 < length n := by
  have := dpos
  have := qpos
  unfold length
  positivity

theorem length_eq {m : ℕ} (h : 2 ≤ m) :
    length (m-2)=(m:ℝ)+2/Real.sqrt 3 := by
  have e : ((m-2:ℕ):ℝ)=(m:ℝ)-2 := by rw [Nat.cast_sub h]; norm_num
  unfold length
  rw [e,show Real.sqrt 3 = 2*q by unfold q; ring]
  apply mul_right_cancel₀ (show 2*q ≠ 0 by linarith [qpos])
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by linarith [qpos])]
  unfold d
  linear_combination (16*q/3+8/3)*qq

theorem center (P : Square) {r : ℝ} (hr : 0 < r) :
    ∃ x y : ℝ, r*(2*q*d+x+y/2)=P.x ∧ r*(d+q*y)=P.y := by
  let y := (P.y/r-d)/q
  refine ⟨P.x/r-2*q*d-y/2,y,?_,?_⟩
  · rw [show 2*q*d+(P.x/r-2*q*d-y/2)+y/2=P.x/r by ring,mul_div_cancel₀ _ hr.ne']
  · unfold y
    rw [mul_div_cancel₀ _ qpos.ne',add_sub_cancel,mul_div_cancel₀ _ hr.ne']

theorem wall_scale {a r w : ℝ} (h : r < a) {u v : ℝ} (k : a*half u v ≤ r*w)
    (hr : 0 < r) : half u v ≤ w := by
  have t : 0 ≤ half u v := by unfold half; positivity
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right h.le t).trans k) hr

theorem normalized {n : ℕ} {P : Square} {a L r x y : ℝ}
    (ha : 0 < a) (f : P.box a ⊆ Triangle L) (hr : 0 < r)
    (h : r < a) (w : L ≤ r*length n)
    (i : r*(2*q*d+x+y/2)=P.x) (j : r*(d+q*y)=P.y) :
    Domain n P.c P.B (-P.s) P.D x y (n-x-y) := by
  obtain ⟨p,b,t⟩ := walls ha f
  rw [← i,← j] at p t
  rw [← j] at b
  refine ⟨P.frame,by ring,wall_scale h ?_ hr,wall_scale h b hr,wall_scale h ?_ hr⟩
  · linarith only [p,congrArg (fun z : ℝ => 2*r*d*z) qq]
  · linarith only [t,mul_le_mul_of_nonneg_left w qpos.le,congrArg (r*·) (width n),
      congrArg (fun z : ℝ => 2*r*d*z) qq]

theorem scale_hit {P : Square} {a r x y : ℝ} {i j : ℕ}
    (hr : 0 < r) (h : r < a)
    (u : r*(2*q*d+x+y/2)=P.x) (v : r*(d+q*y)=P.y)
    (t : At P.c P.B (-P.s) P.D x y i j) :
    point r i j ∈ interior (P.box a) := by
  have e {A B : ℝ} (k : |A*(i-x)+B*(j-y)| ≤ 1/2) :
      |r*(A*(i-x)+B*(j-y))| < a/2 := by
    rw [abs_mul,abs_of_pos hr]
    linarith only [mul_le_mul_of_nonneg_left k hr.le,h]
  unfold point
  apply inside
  · rw [← u,← v]
    convert e t.1 using 2
    unfold Square.B
    ring
  · rw [← u,← v]
    convert e t.2 using 2
    unfold Square.D
    ring

theorem captured {n : ℕ} {P : Square} {a L r : ℝ}
    (ha : 0 < a) (f : P.box a ⊆ Triangle L) (hr : 0 < r)
    (h : r < a) (w : L ≤ r*length n) :
    ∃ i j k : ℕ, i+j+k=n ∧ point r i j ∈ interior (P.box a) := by
  obtain ⟨x,y,u,v⟩ := center P hr
  obtain ⟨i,j,k,t,b⟩ := cover (normalized ha f hr h w u v)
  exact ⟨i,j,k,t,scale_hit hr h u v b⟩

end EquiGrid
