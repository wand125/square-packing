import GeoInit

noncomputable section
namespace S11.Trial.Init
open Arc

def Slope (t : Window) (neg : Bool) (x y : ℝ) : Prop :=
  let u := if neg then -y else y
  y < x ∧ t.lo*x ≤ 1000*(x+u) ∧ 1000*(x+u) ≤ t.hi*x

variable {a : Tile} {t : Window} {x y n i k : Nat} {neg : Bool} {A : Box}

theorem slope_nat (h : angle t neg x y=true) : Slope t neg x y := by
  cases neg <;> simp only [angle,Slope,Bool.and_eq_true,Nat.ble_eq,Bool.false_eq_true,
    if_false,if_true] at *
  · rw [mul_add]
    exact ⟨by exact_mod_cast (show y<x from h.1),by exact_mod_cast h.2.1,by exact_mod_cast h.2.2⟩
  · have h1 : t.lo*(x:ℝ)+1000*y ≤ 1000*x := by exact_mod_cast h.2.1
    have h2 : 1000*(x:ℝ) ≤ t.hi*x+1000*y := by exact_mod_cast h.2.2
    exact ⟨by exact_mod_cast (show y<x from h.1),by linarith,by linarith⟩

theorem slope_div {x y d : ℝ} (e : 0<d) (h : Slope t neg x y) : Slope t neg (x/d) (y/d) := by
  refine ⟨div_lt_div_of_pos_right h.1 e,?_⟩
  have u := h.2
  rw [show (if neg then -(y/d) else y/d)=(if neg then -y else y)/d by split <;> simp [neg_div],
    ← add_div,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right u.1 e.le,div_le_div_of_nonneg_right u.2 e.le⟩

theorem slope_mix {l h p x₀ y₀ x₁ y₁ : ℝ} (u : Blend l h p)
    (v : Slope t neg x₀ y₀) (w : Slope t neg x₁ y₁) :
    Slope t neg (u.a*x₀+u.b*x₁) (u.a*y₀+u.b*y₁) := by
  refine ⟨?_,?_⟩
  · exact u.mix_lt v.1 w.1
  have b := And.intro (mul_le_mul_of_nonneg_left v.2.1 u.posA) (mul_le_mul_of_nonneg_left w.2.1 u.posB)
  have d := And.intro (mul_le_mul_of_nonneg_left v.2.2 u.posA) (mul_le_mul_of_nonneg_left w.2.2 u.posB)
  cases neg <;> dsimp at b d ⊢ <;> constructor <;> linarith only [b.1,b.2,d.1,d.2]

def Loc (t : Window) (a : Tile) : Prop :=
  let z := t.rect
  let x := (cap:ℝ)-a.x
  let y := (cap:ℝ)-a.y
  z.l+1 ≤ x ∧ x+1 ≤ z.r ∧ z.b+1 ≤ y ∧ y+1 ≤ z.u

def Tilt (t : Window) (neg : Bool) (a : Tile) :=
  Slope t neg a.c a.s ∨ Slope t (!neg) a.s a.c

def Goal (i : Nat) (a : Tile) : Prop :=
  let t := target (place i)
  Loc t a ∧ Tilt t false a


theorem loc_of (p : A.holds a) (h : inside t.rect A = true) : Loc t a := by
  simp only [inside,Bool.and_eq_true,Nat.ble_eq,and_assoc] at h
  have axis {x : ℝ} {l r u v : Nat} (lo : (l:ℝ)≤x) (hi : x≤r)
      (a : u+r+1≤cap) (b : cap+1≤v+l) : (u:ℝ)+1 ≤ (cap:ℝ)-x ∧ (cap:ℝ)-x+1 ≤ v := by
    have h1 : u+(r:ℝ)+1 ≤ cap := by exact_mod_cast a
    have h2 : (cap:ℝ)+1 ≤ v+l := by exact_mod_cast b
    constructor <;> linarith
  exact ⟨(axis p.1 p.2.1 h.1 h.2.1).1,(axis p.1 p.2.1 h.1 h.2.1).2,
    axis p.2.2.1 p.2.2.2 h.2.2.1 h.2.2.2⟩

theorem tilt_of {neg horizontal : Bool} (hn : 0<n) (h : k<n)
    (p : a.band n k (k+1))
    (b : passes t neg horizontal n k = true) (d : passes t neg horizontal n (k+1) = true) :
    Tilt t neg a := by
  obtain ⟨p₁,p₂⟩ := band hn p
  obtain ⟨u⟩ := blend (lo _ _) (ld hn (Nat.lt_succ_self k)) p₁ p₂
  have aa := u.eq 1 0
  have bb := u.eq 0 1
  simp only [lin,mul_one,mul_zero,add_zero,zero_add] at aa bb
  change Slope t neg (C a.p) (S a.p) ∨ Slope t (!neg) (S a.p) (C a.p)
  rw [aa,bb]
  cases horizontal
  · right
    apply slope_mix u
    · rw [(divides hn h.le).1,(divides hn h.le).2]
      exact slope_div (pos hn _) (slope_nat b)
    rw [(divides hn h).1,(divides hn h).2]
    exact slope_div (pos hn _) (slope_nat d)
  left
  apply slope_mix u
  · rw [(divides hn h.le).1,(divides hn h.le).2]
    exact slope_div (pos hn _) (slope_nat b)
  rw [(divides hn h).1,(divides hn h).2]
  exact slope_div (pos hn _) (slope_nat d)

end S11.Trial.Init
