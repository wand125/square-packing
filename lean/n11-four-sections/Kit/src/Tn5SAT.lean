import Tn5Width

noncomputable section
namespace Tn5.SAT
open Sq
variable {A B : Sq} {x y c s : ℝ}

/-- In the frame of A the common point is (u,v). The two remaining
    coordinates are the projections from that point to B, with one sign
    reversed. Strict bounds on all four put the point in both interiors. -/
private def Common (c s x y : ℝ) :=
  ∃ u v : ℝ, |u| < 1/2 ∧ |v| < 1/2 ∧
    |c*(x-u)+s*(y-v)| < 1/2 ∧ |s*(x-u)-c*(y-v)| < 1/2

/-- If x is the largest projection and the frames are not parallel,
    pull a corner of B towards its centre by the factor 2|x|/(1+c+s).
    The other two projection bounds control the height in A. -/
private theorem leading (hc : 0<c) (hs : 0<s) (n : c^2+s^2=1)
    (r : |x| < (1+c+s)/2) (p : |c*x+s*y| ≤ |x|) (q : |s*x-c*y| ≤ |x|) :
    Common c s x y := by

  let w := 1+c+s
  let u := x/w
  let v := y-(s-c)*u
  have pos : 0<w := by unfold w; positivity
  have e : (1+c+s)*u=x := mul_div_cancel₀ x pos.ne'
  have fx : c*(x-u)+s*(y-v)=u := by unfold v; linear_combination u*n-c*e
  have fy : s*(x-u)-c*(y-v)=u := by unfold v; linear_combination u*n-s*e
  have ux : |u|<1/2 := by
    rw [show u=x/w from rfl,abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    unfold w
    linarith only [r]
  refine ⟨u,v,ux,?_,by rwa [fx],by rwa [fy]⟩
  -- Both residuals have the same sign. Their product is cs(u²−v²).
  have side : 0 ≤ (c*x+s*y-x)*(s*x-c*y-x) := by
    rw [abs_le] at p q
    rcases le_total 0 x with t|t
    · rw [abs_of_nonneg t] at p q
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr p.2) (sub_nonpos.mpr q.2)
    rw [abs_of_nonpos t] at p q
    exact mul_nonneg (by linarith only [p.1]) (by linarith only [q.1])
  rw [show c*x+s*y-x=s*(v-u) by linarith only [fx,e],
    show s*x-c*y-x= -c*(v+u) by linarith only [fy,e]] at side
  have small : v^2 ≤ u^2 := le_of_mul_le_mul_left (by linarith only [side]) (mul_pos hc hs)
  exact lt_of_le_of_lt (sq_le_sq.mp small) ux

private theorem positive (n : c^2+s^2=1)
    (r : max |x| |y| < (1+c+s)/2)
    (m : max |c*x+s*y| |s*x-c*y| ≤ max |x| |y|) : Common c s x y := by
  by_cases k : max |x| |y| < 1

  · have p := max_lt_iff.mp k
    have q := max_lt_iff.mp (lt_of_le_of_lt m k)
    simp only [abs_lt] at p q
    refine ⟨x/2,y/2,?_,?_,?_,?_⟩ <;> rw [abs_lt] <;>
      constructor <;> linarith only [p.1.1,p.1.2,p.2.1,p.2.2,q.1.1,q.1.2,q.2.1,q.2.2]
  have gt : 1<c+s := by linarith only [not_lt.mp k,r]
  have a : 0<c := by nlinarith only [n,gt,sq_nonneg c,sq_nonneg (1-s)]
  have b : 0<s := by nlinarith only [n,gt,sq_nonneg s,sq_nonneg (1-c)]
  rcases le_total |y| |x| with e|e
  · rw [max_eq_left e] at m r
    exact leading a b n r (max_le_iff.mp m).1 (max_le_iff.mp m).2
  rw [max_eq_right e] at m r
  obtain ⟨u,v,i,j,h,g⟩ := leading (x:=y) (y:= -x) a b n r
    (by rw [show c*y+s*(-x)= -(s*x-c*y) by ring,abs_neg];exact (max_le_iff.mp m).2)
    (by rw [show s*y-c*(-x)=c*x+s*y by ring];exact (max_le_iff.mp m).1)
  refine ⟨-v,u,by rwa [abs_neg],i,?_,?_⟩
  · rwa [show c*(x- -v)+s*(y-u)=s*(y-u)-c*(-x-v) by ring]
  rwa [show s*(x- -v)-c*(y-u)= -(c*(y-u)+s*(-x-v)) by ring,abs_neg]

private def reach (A B : Sq) :=
  max |A.c*(B.x-A.x)+A.s*(B.y-A.y)| |A.c*(B.y-A.y)-A.s*(B.x-A.x)|

private theorem cosine (ha : A.Unit) (hb : B.Unit) : 0 ≤ A.c*B.c + A.s*B.s := by
  have z := mul_le_mul ha.2 hb.2 (abs_nonneg _) ha.c_nonneg
  rw [← abs_mul] at z
  linarith only [z,neg_le_abs (A.s*B.s)]

private theorem bound (ha : A.Unit) (hb : B.Unit) (g : ¬Sep A B) :
    reach A B < (1+(A.c*B.c+A.s*B.s)+|A.c*B.s-A.s*B.c|)/2 := by
  have gap {u v : ℝ} (d : A.Axis u v) :
      |u*(B.x-A.x)+v*(B.y-A.y)| < A.w u v+B.w u v := by
    rw [abs_lt]
    refine ⟨lt_of_not_ge fun e => g ⟨-u,-v,.inl d.neg,?_⟩,lt_of_not_ge fun e => g ⟨u,v,.inl d,e⟩⟩
    unfold Along
    rw [Sq.w_neg,Sq.w_neg]
    linarith only [e]
  have p := gap (u:=A.c) (v:=A.s) (.inl ⟨rfl,rfl⟩)
  have q := gap (u:= -A.s) (v:=A.c) (.inr (.inl ⟨rfl,rfl⟩))
  have turn (T : Sq) : T.w (-A.s) A.c = T.w A.c A.s := by
    unfold Sq.w
    rw [show T.c * -A.s + T.s*A.c= -(T.c*A.s-T.s*A.c) by ring,
        show T.c*A.c-T.s * -A.s=T.c*A.c+T.s*A.s by ring,abs_neg,add_comm]
  rw [turn,turn,show -A.s*(B.x-A.x)+A.c*(B.y-A.y)=A.c*(B.y-A.y)-A.s*(B.x-A.x) by ring] at q
  have w : A.w A.c A.s+B.w A.c A.s = (1+(A.c*B.c+A.s*B.s)+|A.c*B.s-A.s*B.c|)/2 := by
    unfold Sq.w
    rw [show A.c*A.c+A.s*A.s=1 by linear_combination ha.1,
      show A.c*A.s-A.s*A.c=0 by ring,abs_one,abs_zero,
      show B.c*A.s-B.s*A.c= -(A.c*B.s-A.s*B.c) by ring,abs_neg,
      abs_of_nonneg (cosine hb ha)]
    ring
  exact max_lt_iff.mpr ⟨lt_of_lt_of_eq p w,lt_of_lt_of_eq q w⟩

private theorem facing (ha : A.Unit) (hb : B.Unit) (g : ¬Sep A B) (m : reach B A ≤ reach A B) :
    ∃ p q : ℝ, A.Inn p q ∧ B.Inn p q := by
  let c := A.c*B.c+A.s*B.s
  let s := A.c*B.s-A.s*B.c
  let x := A.c*(B.x-A.x)+A.s*(B.y-A.y)
  let y := A.c*(B.y-A.y)-A.s*(B.x-A.x)
  have n : c^2+s^2=1 := (ha.frame B.c B.s).trans hb.1
  have e : c*x+s*y= -(B.c*(A.x-B.x)+B.s*(A.y-B.y)) := by
    dsimp [c,s,x,y]
    linear_combination (B.c*(B.x-A.x)+B.s*(B.y-A.y))*ha.1
  have f : s*x-c*y=B.c*(A.y-B.y)-B.s*(A.x-B.x) := by
    dsimp [c,s,x,y]
    linear_combination (B.s*(B.x-A.x)-B.c*(B.y-A.y))*ha.1
  have l : max |x| |y| < (1+c+|s|)/2 := bound ha hb g
  have k : max |c*x+s*y| |s*x-c*y| ≤ max |x| |y| := by rw [e,f,abs_neg];exact m
  have o : Common c s x y := by
    rcases le_total 0 s with t|t
    · rw [abs_of_nonneg t] at l
      exact positive n l k
    rw [abs_of_nonpos t] at l
    obtain ⟨u,v,i,j,r,d⟩ := positive (x:=x) (y:= -y) (c:=c) (s:= -s)
      (by simpa only [neg_sq] using n)
      (by rwa [abs_neg])
      (by rwa [show c*x+ -s * -y=c*x+s*y by ring,show -s*x-c * -y= -(s*x-c*y) by ring,
           abs_neg,abs_neg])
    refine ⟨u,-v,i,by rwa [abs_neg],?_,?_⟩
    · rwa [show c*(x-u)+s*(y- -v)=c*(x-u)+ -s*(-y-v) by ring]
    rwa [show s*(x-u)-c*(y- -v)= -(-s*(x-u)-c*(-y-v)) by ring,abs_neg]
  obtain ⟨u,v,i,j,r,d⟩ := o
  refine ⟨A.x+A.c*u-A.s*v,A.y+A.s*u+A.c*v,?_,?_⟩
  · unfold Sq.Inn
    rw [show A.c*(A.x+A.c*u-A.s*v-A.x)+A.s*(A.y+A.s*u+A.c*v-A.y)=u by linear_combination u*ha.1,
      show A.c*(A.y+A.s*u+A.c*v-A.y)-A.s*(A.x+A.c*u-A.s*v-A.x)=v by linear_combination v*ha.1]
    exact ⟨i,j⟩
  unfold Sq.Inn
  dsimp [c,s] at e f r d
  rw [show B.c*(A.x+A.c*u-A.s*v-B.x)+B.s*(A.y+A.s*u+A.c*v-B.y)=
        -((A.c*B.c+A.s*B.s)*(x-u)+(A.c*B.s-A.s*B.c)*(y-v)) by linarith only [e],
      show B.c*(A.y+A.s*u+A.c*v-B.y)-B.s*(A.x+A.c*u-A.s*v-B.x)=
        (A.c*B.s-A.s*B.c)*(x-u)-(A.c*B.c+A.s*B.s)*(y-v) by linarith only [f],abs_neg]
  exact ⟨r,d⟩

/-- Failure of all edge-normal separation tests constructs a common interior point. -/
theorem intersect (ha : A.Unit) (hb : B.Unit) (g : ¬Sep A B) :
    ∃ p q : ℝ, A.Inn p q ∧ B.Inn p q := by
  rcases le_total (reach B A) (reach A B) with e|e
  · exact facing ha hb g e
  obtain ⟨x,y,r,s⟩ := facing hb ha (fun h => g h.symm) e
  exact ⟨x,y,s,r⟩

end Tn5.SAT
