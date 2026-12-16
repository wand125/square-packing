import Tn5Points
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions.SumProd
import Tn5SAT

noncomputable section
/-! The coordinate map is a homeomorphism for every unit direction, without
an angle restriction. Images of the closed and open unit boxes give exactly
the public square and its topological interior. -/
namespace Tn5
open Set
variable {A B : Sq}

private def boxMap (A : Sq) (h : A.c^2+A.s^2=1) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (A.x+A.c*p.1-A.s*p.2,A.y+A.s*p.1+A.c*p.2)
  invFun p := (A.c*(p.1-A.x)+A.s*(p.2-A.y),A.c*(p.2-A.y)-A.s*(p.1-A.x))
  left_inv := by
    rintro ⟨u,v⟩
    ext
    · linear_combination u*h
    · linear_combination v*h
  right_inv := by
    rintro ⟨x,y⟩
    ext
    · linear_combination (x-A.x)*h
    · linear_combination (y-A.y)*h
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem square_box (h : A.c^2+A.s^2=1) :
    Square A = boxMap A h '' (Icc (-(1/2):ℝ) (1/2) ×ˢ Icc (-(1/2):ℝ) (1/2)) := by
  ext p
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    exact ⟨(u,v),⟨abs_le.mp hu,abs_le.mp hv⟩,rfl⟩
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    exact ⟨u,v,abs_le.mpr hu,abs_le.mpr hv,rfl⟩

theorem mem_square (h : A.c^2+A.s^2=1) (p : ℝ × ℝ) :
    p ∈ Square A ↔ A.Has p.1 p.2 := by
  rw [square_box h,Homeomorph.image_eq_preimage_symm]
  simp only [Sq.Has,abs_le]
  rfl

theorem mem_interior (h : A.c^2+A.s^2=1) (p : ℝ × ℝ) :
    p ∈ interior (Square A) ↔ A.Inn p.1 p.2 := by
  rw [square_box h,← Homeomorph.image_interior,interior_prod_eq,interior_Icc,
    Homeomorph.image_eq_preimage_symm]
  simp only [Sq.Inn,abs_lt]
  rfl

private theorem endpoint (t : ℝ) : ∃ a : ℝ, |a| ≤ 1/2 ∧ t*a = -|t|/2 := by
  rcases le_total t 0 with h|h
  · exact ⟨1/2,by norm_num,by rw [abs_of_nonpos h]; ring⟩
  exact ⟨-1/2,by norm_num,by rw [abs_of_nonneg h]; ring⟩

theorem support_min (ha : A.Unit) (u v : ℝ) :
    ∃ x y : ℝ, A.Has x y ∧ u*(x-A.x)+v*(y-A.y)= -A.w u v := by
  obtain ⟨a,ha',hae⟩ := endpoint (A.c*u+A.s*v)
  obtain ⟨b,hb',hbe⟩ := endpoint (A.c*v-A.s*u)
  let p : ℝ × ℝ := (A.x+A.c*a-A.s*b,A.y+A.s*a+A.c*b)
  have hp : p ∈ Square A := ⟨a,b,ha',hb',rfl⟩
  refine ⟨p.1,p.2,(mem_square ha.1 p).mp hp,?_⟩
  simp only [p,Sq.w]
  linarith only [hae,hbe]

/-- A projection separating the two squares precludes any common interior
    point. The direct overlap witness then gives a separating edge normal. -/
theorem SAT.along {u v : ℝ} (ha : A.Unit) (hb : B.Unit)
    (hn : 0<u^2+v^2) (hs : Along A B u v) : Sep A B := by
  by_contra g
  obtain ⟨x,y,i,j⟩ := SAT.intersect ha hb g
  exact hs.out ha hb hn i.has j

theorem axis_of_disjoint (ha : A.Unit) (hb : B.Unit)
    (hd : Disjoint (interior (Square A)) (interior (Square B))) : Sep A B := by
  by_contra g
  obtain ⟨x,y,i,j⟩ := SAT.intersect ha hb g
  exact disjoint_left.mp hd ((mem_interior ha.1 (x,y)).mpr i) ((mem_interior hb.1 (x,y)).mpr j)

theorem disjoint_of_axis (ha : A.Unit) (hb : B.Unit) (hs : Sep A B) :
    Disjoint (interior (Square A)) (interior (Square B)) := by
  rw [disjoint_left]
  intro p hp hq
  exact hs.out ha hb ((mem_interior ha.1 p).mp hp).has ((mem_interior hb.1 p).mp hq)
end Tn5
