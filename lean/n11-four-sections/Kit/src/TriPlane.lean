import TriGeoNat
import GeoInit

noncomputable section
namespace S11.Tri.Local
open Trial
variable {I J K : Span} {u v : ℝ} {p q h : Int} {a : Tile} {A B : Oct}

def within (I : Span) (u : ℝ) := I.1 ≤ u ∧ u ≤ I.2

theorem multi (f : within I u) (g : within J u) (h : within K u) :
    within (infs I J K) u := by
  simp only [within,infs,Nat.cast_max,Nat.cast_min]
  exact ⟨max_le f.1 (max_le g.1 h.1),le_min f.2 (le_min g.2 h.2)⟩

theorem projection (f : within I u) (p : Int) : (p:ℝ)*u ≤ topV I p := by
  by_cases w : 0 ≤ p
  · rw [topV,if_pos w,Int.cast_mul,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left f.2 (by exact_mod_cast w)
  rw [topV,if_neg w,Int.cast_mul,Int.cast_natCast]
  exact mul_le_mul_of_nonpos_left f.1 (by exact_mod_cast (le_of_not_ge w))

private theorem reach {m d : Nat} {w : ℝ} (h : 0<m) (p : (m:ℝ)*w ≤ d) :
    w ≤ (((d+m-1)/m:Nat):ℝ) :=
  ((le_div_iff₀' (by positivity : 0<(m:ℝ))).mpr p).trans (Arc.ceil_div d m h)

/-- Only nonnegative slack can occur for a real point that passes the cut.
    Its upper rounding is just the ordinary natural-number ceiling. -/
theorem narrow_of (f : within I u) (g : within J v)
    (ok : (h:ℝ) ≤ p*u+q*v) : within (narrow I J p q h) u := by
  by_cases e : p=0
  · simp only [narrow,if_pos e]; exact f
  let s := topV I p + topV J q - h
  have a := projection f p
  have b := projection g q
  have z : 0 ≤ s := by
    have t : (0:ℝ) ≤ s := by
      dsimp [s]
      push_cast
      linarith only [a,b,ok]
    exact_mod_cast t
  have hn := Int.natAbs_pos.mpr e
  have live : ¬s+2*(p.natAbs:Int)≤1 := by omega
  have val : (s.toNat:ℝ)=(topV I p:ℝ)+(topV J q:ℝ)-h := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg z]
    simp only [s,Int.cast_sub,Int.cast_add]
  dsimp only [narrow]
  rw [if_neg e,if_neg live]
  by_cases w : 0 < p
  · have eq : (p.natAbs:ℝ)=p := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos w]
    have d : (p.natAbs:ℝ)*(I.2-u) ≤ s.toNat := by
      rw [val,eq,topV,if_pos w.le,Int.cast_mul,Int.cast_natCast]
      linarith only [b,ok]
    simp only [if_pos w,within,Nat.cast_max]
    exact ⟨max_le f.1 (Init.infer_sub (by linarith only [reach hn d])
      ((Nat.cast_nonneg _).trans f.1)),f.2⟩
  have t := lt_of_le_of_ne (le_of_not_gt w) e
  have eq : (p.natAbs:ℝ) = -(p:ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg t,Int.cast_neg]
  have d : (p.natAbs:ℝ)*(u-I.1) ≤ s.toNat := by
    rw [val,eq,topV,if_neg (not_le.mpr t),Int.cast_mul,Int.cast_natCast]
    linarith only [b,ok]
  simp only [if_neg w,within,Nat.cast_min,Nat.cast_add]
  exact ⟨f.1,le_min f.2 (by linarith only [reach hn d])⟩

theorem bands (z : A.holds a) :
    within (xband A) a.x ∧ within (yband A) a.y ∧
    within (plus A) (a.x+a.y) ∧ within (minus A) (a.x-a.y+3877084) :=
  ⟨⟨z.1.1,z.1.2.1⟩,⟨z.1.2.2.1,z.1.2.2.2⟩,⟨z.2.1,z.2.2.1⟩,z.2.2.2⟩

theorem put_of {X Y M D : Span} (x : within X a.x) (y : within Y a.y)
    (m : within M (a.x+a.y)) (d : within D (a.x-a.y+3877084)) :
    (put X Y M D).holds a :=
  ⟨⟨x.1,x.2,y.1,y.2⟩,m.1,m.2,d⟩

set_option maxHeartbeats 1000000 in
theorem refine_of (z : A.holds a) (ok : (h:ℝ) ≤ p*a.x+q*a.y) :
    (refineOct A p q h).holds a := by
  obtain ⟨x,y,m,d⟩ := bands z
  dsimp only [refineOct]
  refine put_of
    (multi (narrow_of x y ok) (narrow_of x m ?_) (narrow_of x d ?_))
    (multi (narrow_of y x (ok.trans (add_comm _ _).le)) (narrow_of y m ?_) (narrow_of y d ?_))
    (multi (narrow_of m x ?_) (narrow_of m y ?_) (narrow_of m d ?_))
    (multi (narrow_of d x ?_) (narrow_of d y ?_) (narrow_of d m ?_))
  all_goals (push_cast; linarith only [ok])

theorem high_bound (z : A.holds a) (p q : Int) :
    (p:ℝ)*a.x+(q:ℝ)*a.y ≤ (high A p q:ℝ) := by
  obtain ⟨x,y,m,d⟩ := bands z
  have either {u : ℝ} {i j : Int} (l : u ≤ (i:ℝ)) (r : u ≤ (j:ℝ)) :
      u ≤ ((min i j:Int):ℝ) := by
    rcases le_total i j with h|h
    · rw [min_eq_left h]; exact l
    rw [min_eq_right h]; exact r
  dsimp only [high]
  apply either
  · rw [Int.cast_add]
    exact add_le_add (projection x p) (projection y q)
  have a₁ := projection y (q-p)
  have a₂ := projection x (p-q)
  have a₃ := projection y (p+q)
  have a₄ := projection x (p+q)
  have a₅ := projection d (-q)
  push_cast at a₁ a₂ a₃ a₄ a₅
  split <;> split <;> push_cast
  · linarith only [projection m p,a₁]
  · linarith only [projection m q,a₂]
  · linarith only [projection d p,a₃]
  · linarith only [a₅,a₄]

theorem clip_of (z : A.holds a) (ok : (h:ℝ) ≤ p*a.x+q*a.y) :
    (clip A p q h).holds a := by
  have e : h ≤ high A p q := Int.cast_le.mp (ok.trans (high_bound z p q))
  rw [clip,if_neg (not_lt.mpr e)]
  split
  · exact z
  exact refine_of z ok

theorem unite_of (u : A.holds a ∨ B.holds a) : (unite A B).holds a := by
  have j : (A.join B).holds a := by
    simp only [Oct.join,Oct.holds,Oct.rect,Box.holds,Nat.cast_max,Nat.cast_min,min_le_iff,le_max_iff]
    rcases u with ⟨⟨x,X,y,Y⟩,p,P,d,D⟩|⟨⟨x,X,y,Y⟩,p,P,d,D⟩
    · exact ⟨⟨.inl x,.inl X,.inl y,.inl Y⟩,.inl p,.inl P,.inl d,.inl D⟩
    exact ⟨⟨.inr x,.inr X,.inr y,.inr Y⟩,.inr p,.inr P,.inr d,.inr D⟩
  rcases u with h|h
  · simp only [unite,if_pos ((A.valid_iff).mpr (Oct.holds_valid h))]
    split <;> assumption
  simp only [unite,if_pos ((B.valid_iff).mpr (Oct.holds_valid h))]
  split <;> assumption

end S11.Tri.Local
