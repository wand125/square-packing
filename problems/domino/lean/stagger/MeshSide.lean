import MeshShoulder
import MeshTriangle

/-! The missing mark at the projected wall is never needed. -/
noncomputable section
namespace Stagger
variable {m i : ℕ} {c s p x y j : ℝ}

theorem left_tile (i0 : 0 < i) (im : i < m) (unit : c^2+s^2=1)
    (p0 : 0 < p) (p1 : p < 1) (wall : h c s ≤ p*x)
    (x0 : (i:ℝ)-1/2 ≤ x) (x1 : x ≤ i) (lo : j ≤ y) (hi : y ≤ j+q) :
    AR m c s p x y j ∨ BR m c s p x y (j+q) := by
  let f : ℝ := i - x
  let u : ℝ := y - j
  have f0 : 0 ≤ f := sub_nonneg.mpr x1
  have f1 : f ≤ 1/2 := by unfold f; linarith only [x0]
  have u0 : 0 ≤ u := sub_nonneg.mpr lo
  have u1 : u ≤ q := by unfold u; linarith only [hi]
  have a (k : Hit c s (p*f) (-u)) : AR m c s p x y j := by
    refine ⟨i,i0,im,?_⟩
    unfold At
    rw [show j-y = -u by unfold u; ring]
    exact k
  have b (k : Hit c s (p*(f-1/2)) (q-u)) : BR m c s p x y (j+q) := by
    refine ⟨i-1,by omega,?_⟩
    rw [At,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,
      show (i:ℝ)-1+1/2-x = f-1/2 by unfold f; ring,
      show j+q-y = q-u by unfold u; ring]
    exact k
  rcases le_total (2*q*f) u with high | low
  · rcases trio_above unit p0 p1 f0 u1 high with r|r|r
    · exact Or.inl (a r)
    · exact Or.inr (b r)
    · right
      refine ⟨i,im,?_⟩
      rw [At,show (i:ℝ)+1/2-x = f+1/2 by unfold f; ring,
        show j+q-y = q-u by unfold u; ring]
      exact r
  by_cases mid : 1 < i
  · rcases trio_below unit p0 p1 f1 u0 low with r|r|r
    · exact Or.inl (a r)
    · left
      refine ⟨i-1,by omega,by omega,?_⟩
      rw [At,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,
        show (i:ℝ)-1-x = f-1 by unfold f; ring,
        show j-y = -u by unfold u; ring]
      exact r
    · exact Or.inr (b r)
  have gap : p*f < 1-h c s := by
    unfold f
    rw [show i = 1 by omega,Nat.cast_one]
    linarith only [p1,wall]
  have cond : u < 1/2 ∨ p*(1/2-f) ≤ 1/4 := by
    rcases le_total f (1/4) with r|r
    · left
      linarith only [low,qhi,mul_le_mul_of_nonneg_left r qpos.le]
    · right
      linarith only [p1,mul_le_mul_of_nonneg_left r p0.le]
  rcases shoulder unit (mul_nonneg p0.le f0) (mul_nonneg p0.le (sub_nonneg.mpr f1))
      (by linarith only [p1]) gap u0 (sub_nonneg.mpr u1) (by ring) cond with r|r
  · exact Or.inl (a r)
  · right
    apply b
    rw [show p*(f-1/2) = -(p*(1/2-f)) by ring,← neg_neg (q-u)]
    exact revxy r

theorem AR.reflectX (hit : AR m c (-s) p (m-x) y j) : AR m c s p x y j := by
  obtain ⟨i,i0,im,pt⟩ := hit
  refine ⟨m-i,by omega,by omega,?_⟩
  rw [At,Nat.cast_sub im.le,
    show p*((m:ℝ)-i-x) = -(p*(i-((m:ℝ)-x))) by ring]
  exact flipx pt

theorem BR.reflectX (hit : BR m c (-s) p (m-x) y j) : BR m c s p x y j := by
  obtain ⟨i,im,pt⟩ := hit
  refine ⟨m-(i+1),by omega,?_⟩
  rw [At,Nat.cast_sub (show i+1 ≤ m by omega),Nat.cast_add,Nat.cast_one,
    show p*((m:ℝ)-(i+1)+1/2-x) = -(p*(i+1/2-((m:ℝ)-x))) by ring]
  exact flipx pt

theorem strict_wall (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (wall : h c s ≤ p*x) : 1/2 < x := by
  by_contra! z
  linarith only [wall,halflo unit,p1,mul_le_mul_of_nonneg_left z p0.le]

theorem between (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (left : h c s ≤ p*x) (right : h c s ≤ p*(m-x)) (lo : j ≤ y) (hi : y ≤ j+q) :
    AR m c s p x y j ∨ BR m c s p x y (j+q) := by
  have x0 := strict_wall unit p0 p1 left
  have x1 := strict_wall unit p0 p1 right
  let i : ℕ := ⌊x+1/2⌋₊
  have l : (i:ℝ) ≤ x+1/2 := Nat.floor_le (by linarith only [x0])
  have r : x+1/2 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have i0 : 0 < i := by exact_mod_cast (by linarith only [x0,r] : (0:ℝ) < i)
  have im : i < m := by exact_mod_cast (by linarith only [x1,l] : (i:ℝ) < m)
  rcases le_total x (i:ℝ) with w|w
  · exact left_tile i0 im unit p0 p1 left (by linarith only [l]) w lo hi
  have rx : h c (-s) ≤ p*((m:ℝ)-x) := by simpa only [h,abs_neg] using right
  apply Or.imp AR.reflectX BR.reflectX
  apply left_tile (i:=m-i) (by omega) (by omega) (by linarith only [unit]) p0 p1 rx _ _ lo hi
  · rw [Nat.cast_sub im.le]
    linarith only [r]
  · rw [Nat.cast_sub im.le]
    linarith only [w]

theorem reversed_between (unit : c^2+s^2=1) (p0 : 0 < p) (p1 : p < 1)
    (left : h c s ≤ p*x) (right : h c s ≤ p*(m-x)) (lo : j ≤ y) (hi : y ≤ j+q) :
    BR m c s p x y j ∨ AR m c s p x y (j+q) := by
  have z : h c (-s) = h c s := by simp [h]
  rcases between (m:=m) (c:=c) (s:=-s) (x:=x) (j:=-(j+q)) (y:=-y)
      (by linarith only [unit]) p0 p1 (by rwa [z]) (by rwa [z])
      (by linarith only [hi]) (by linarith only [lo]) with a|a
  · obtain ⟨i,ip,im,k⟩ := a
    right
    refine ⟨i,ip,im,?_⟩
    rw [At,show j+q-y = -(-(j+q)- -y) by ring]
    exact flipy k
  · obtain ⟨i,im,k⟩ := a
    left
    refine ⟨i,im,?_⟩
    rw [At,show j-y = -(-(j+q)+q- -y) by ring]
    exact flipy k

end Stagger
