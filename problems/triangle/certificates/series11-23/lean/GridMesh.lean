import GridBase

/-! The three-vertex argument, adapted from the 9-square right triangle proof. -/
noncomputable section
namespace EquiGrid

def Row (x y z : ℝ) : Prop := |x-y| ≤ 1 ∧ |x-z| ≤ 1 ∧ |y-z| ≤ 1

/-- Choose each sign so that all three projections are at least −1/2. -/
theorem orient {x y z : ℝ} (h : Row x y z) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ -(1/2) ≤ s*x ∧ -(1/2) ≤ s*y ∧ -(1/2) ≤ s*z := by
  by_cases ok : -(1/2) ≤ x ∧ -(1/2) ≤ y ∧ -(1/2) ≤ z
  · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using ok⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  simp only [Row,abs_le] at h
  by_contra! bad
  apply ok
  rcases h with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
  by_cases h1 : -1*x < -(1/2)
  · exact ⟨by linarith,by linarith,by linarith⟩
  by_cases h2 : -1*y < -(1/2)
  · exact ⟨by linarith,by linarith,by linarith⟩
  have h3 := bad (by linarith) (by linarith)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem outside {s t u v : ℝ} (hs : s=1 ∨ s = -1) (ht : t=1 ∨ t = -1)
    (a : -(1/2) ≤ s*u) (b : -(1/2) ≤ t*v)
    (bad : ¬ (|u| ≤ 1/2 ∧ |v| ≤ 1/2)) : 0 < s*u+t*v := by
  by_contra! h
  apply bad
  rw [abs_le,abs_le]
  constructor
  · rcases hs with rfl|rfl <;> constructor <;> linarith
  · rcases ht with rfl|rfl <;> constructor <;> linarith

theorem hit {a b c x y z u v w : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (sm : a+b+c=1)
    (h : Row x y z) (k : Row u v w) (r : a*x+b*y+c*z=0) (d : a*u+b*v+c*w=0) :
    (|x| ≤ 1/2 ∧ |u| ≤ 1/2) ∨ (|y| ≤ 1/2 ∧ |v| ≤ 1/2) ∨ (|z| ≤ 1/2 ∧ |w| ≤ 1/2) := by
  obtain ⟨s,hs,f,g,i⟩ := orient h
  obtain ⟨t,ht,j,l,m⟩ := orient k
  by_contra hh
  obtain ⟨p,q,r'⟩ := (show ¬(|x| ≤ 1/2 ∧ |u| ≤ 1/2) ∧ ¬(|y| ≤ 1/2 ∧ |v| ≤ 1/2) ∧
      ¬(|z| ≤ 1/2 ∧ |w| ≤ 1/2) from by simpa only [not_or] using hh)
  have h1 := outside hs ht f j p
  have h2 := outside hs ht g l q
  have h3 := outside hs ht i m r'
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

variable {A B C D x y i j f : ℝ}

theorem mesh_row (h : A^2+C^2=1) (l : B^2+D^2=1)
    (t : (A-B)^2+(C-D)^2=1) (g : f=1 ∨ f= -1) :
    Row (A*(i-x)+B*(j-y)) (A*(i+f-x)+B*(j-y)) (A*(i-x)+B*(j+f-y)) := by
  have a := comp h
  have b := comp l
  have ab := comp t
  simp only [Row,abs_le] at *
  rcases g with rfl|rfl <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem mesh_triangle (u : Frame A B C D)
    (k : f=1 ∨ f= -1) {a b : ℝ}
    (s : 0 ≤ a) (t : 0 ≤ b) (m : a+b ≤ 1) (p : x=i+f*a) (r : y=j+f*b) :
    At A B C D x y i j ∨ At A B C D x y (i+f) j ∨ At A B C D x y i (j+f) := by
  unfold At
  apply hit (show 0 ≤ 1-a-b by linarith) s t (by ring)
  · exact mesh_row u.l u.r u.t k
  · exact mesh_row (C:=A) (D:=B) (by linarith [u.l]) (by linarith [u.r]) (by linarith [u.t]) k
  · rw [p,r]; ring
  · rw [p,r]; ring

theorem mesh {n : ℕ} (u : Frame A B C D)
    (p : 0 ≤ x) (r : 0 ≤ y) (sm : x+y ≤ n) : Marked n A B C D x y := by
  let i := ⌊x⌋₊
  let j := ⌊y⌋₊
  have a : (i:ℝ) ≤ x := Nat.floor_le p
  have b : (j:ℝ) ≤ y := Nat.floor_le r
  have c : x < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have d : y < (j:ℝ)+1 := Nat.lt_floor_add_one _
  rcases lt_or_ge ((i:ℝ)+j) n with k|k
  · have t : i+j < n := by exact_mod_cast k
    rcases le_or_gt (x+y) (i+j+1:ℝ) with h|h
    · rcases mesh_triangle (x:=x) (y:=y) (i:=i) (j:=j) u (Or.inl rfl)
        (show 0 ≤ x-i by linarith) (show 0 ≤ y-j by linarith) (by linarith) (by ring) (by ring) with z|z|z
      · exact ⟨i,j,n-(i+j),by omega,z⟩
      · exact ⟨i+1,j,n-(i+1+j),by omega,by simpa only [Nat.cast_add,Nat.cast_one] using z⟩
      · exact ⟨i,j+1,n-(i+j+1),by omega,by simpa only [Nat.cast_add,Nat.cast_one] using z⟩
    · have v : i+j+1 < n := by exact_mod_cast h.trans_le sm
      rcases mesh_triangle (x:=x) (y:=y) (i:=i+1) (j:=j+1) u (Or.inr rfl)
        (show 0 ≤ i+1-x by linarith) (show 0 ≤ j+1-y by linarith) (by linarith) (by ring) (by ring) with z|z|z
      · exact ⟨i+1,j+1,n-(i+j+2),by omega,by simpa only [Nat.cast_add,Nat.cast_one] using z⟩
      · rw [show (i:ℝ)+1+ -1=i by ring] at z
        exact ⟨i,j+1,n-(i+j+1),by omega,by simpa only [Nat.cast_add,Nat.cast_one] using z⟩
      · rw [show (j:ℝ)+1+ -1=j by ring] at z
        exact ⟨i+1,j,n-(i+1+j),by omega,by simpa only [Nat.cast_add,Nat.cast_one] using z⟩
  · have t : i+j=n := by exact_mod_cast (show (i:ℝ)+j=n by linarith)
    refine ⟨i,j,0,by omega,?_⟩
    rw [show x=i by linarith,show y=j by linarith]
    norm_num [At]
end EquiGrid
