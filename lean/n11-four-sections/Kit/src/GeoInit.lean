import GeoNat
import GeoTurns

noncomputable section
namespace S11.Trial.Init
open Arc

def Fence (a : Tile) : Prop :=
  let w := lin a.p 500000 500000
  w ≤ a.x ∧ a.x + w ≤ cap ∧ w ≤ a.y ∧ a.y + w ≤ cap

def Assigned (m : Box) (a : Tile) : Prop :=
  lin a.p (m.r-a.x) (m.u-a.y) ≤ 500000 ∧
  lin a.p (m.u-a.y) (a.x-m.l) ≤ 500000 ∧
  lin a.p (a.x-m.l) (a.y-m.b) ≤ 500000 ∧
  lin a.p (a.y-m.b) (m.r-a.x) ≤ 500000

def Nearby (m : Box) (a : Tile) : Prop :=
  m.r ≤ a.x+707107 ∧ a.x ≤ m.l+707107 ∧
  m.u ≤ a.y+707107 ∧ a.y ≤ m.b+707107

variable {a : Tile} {A B m : Box} {c i j n k : Nat}

theorem valid_of (h : A.holds a) : valid A=true := by
  simp only [valid,Bool.and_eq_true,Nat.ble_eq]
  exact ⟨by exact_mod_cast h.1.trans h.2.1,by exact_mod_cast h.2.2.1.trans h.2.2.2⟩

theorem norm_of (h : A.holds a) : (norm A).holds a := by rw [norm,if_pos (valid_of h)];exact h

theorem meet_of (g : A.holds a) (h : B.holds a) : (meet A B).holds a := by
  simp only [Box.holds,meet,Nat.cast_max,Nat.cast_min,max_le_iff,le_min_iff]
  exact ⟨⟨g.1,h.1⟩,⟨g.2.1,h.2.1⟩,⟨g.2.2.1,h.2.2.1⟩,g.2.2.2,h.2.2.2⟩

theorem infer_sub {x : ℝ} {l r : Nat} (h : (l:ℝ) ≤ x+r) (p : 0≤x) :
    ((l-r:Nat):ℝ) ≤ x := by
  rcases le_total r l with e|e
  · rw [Nat.cast_sub e];linarith
  rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero];exact p

theorem infer_sum {x : ℝ} {l r : Nat} (h : x+r ≤ (l:ℝ)) (p : 0≤x) :
    x ≤ ((l-r:Nat):ℝ) := by
  have z : r ≤ l := by exact_mod_cast show (r:ℝ) ≤ l by linarith
  rw [Nat.cast_sub z];linarith

theorem wall_one (hn : 0<n) (h : i≤n) :
    (wall n i:ℝ) ≤ lin (arg n i) 500000 500000 := by
  have e := pos hn i
  refine (floor_div ((X n i+Y n i)*500000) (D n i) (by exact_mod_cast e)).trans ?_
  rw [div_le_iff₀ e,mul_comm (lin _ _ _),dual hn h]
  push_cast
  exact le_of_eq (by ring)

theorem wall_two (hn : 0<n) (h : k<n) (b : a.band n k (k+1)) :
    ((min (wall n k) (wall n (k+1)):Nat):ℝ) ≤ lin a.p 500000 500000 := by
  obtain ⟨b₁,b₂⟩ := band hn b
  obtain ⟨u⟩ := blend (lo _ _) (ld hn (Nat.lt_succ_self k)) b₁ b₂
  let w := min (wall n k) (wall n (k+1))
  have p : (w:ℝ) ≤ wall n k := by exact_mod_cast min_le_left _ _
  have q : (w:ℝ) ≤ wall n (k+1) := by exact_mod_cast min_le_right _ _
  rw [u.eq]
  change (w:ℝ) ≤ _
  exact u.lower_bound (Nat.cast_nonneg w) (p.trans (wall_one hn h.le)) (q.trans (wall_one hn h))

def cut (m : Box) (a : Tile) (j : Nat) (p : ℝ) : ℝ :=
  match j with
  | 0 => lin p (m.r-a.x) (m.u-a.y)
  | 1 => lin p (m.u-a.y) (a.x-m.l)
  | 2 => lin p (a.x-m.l) (a.y-m.b)
  | _ => lin p (a.y-m.b) (m.r-a.x)

theorem assigned_of (f : Assigned m a) (j : Nat) : cut m a j a.p ≤ 500000 := by
  rcases j with _|(_|(_|j))
  · exact f.1
  · exact f.2.1
  · exact f.2.2.1
  exact f.2.2.2

theorem cut_blend {l h p : ℝ} (u : Blend l h p) (j : Nat) :
    cut m a j p = u.a*cut m a j l+u.b*cut m a j h := by
  unfold cut
  split <;> exact u.eq _ _

theorem cut_endpoint (hn : 0<n) (b : a.band n k (k+1)) (f : Assigned m a) (j : Nat) :
    cut m a j (arg n k) ≤ 500000 ∨ cut m a j (arg n (k+1)) ≤ 500000 := by
  obtain ⟨g,h⟩ := band hn b
  obtain ⟨u⟩ := blend (lo _ _) (ld hn (Nat.lt_succ_self k)) g h
  have e := assigned_of f j
  rw [cut_blend u] at e
  by_contra! r
  exact (not_lt_of_ge e) ((u.lower_bound (by norm_num : (0:ℝ) ≤ 500000)
    le_rfl le_rfl).trans_lt (u.mix_lt r.1 r.2))

end S11.Trial.Init
