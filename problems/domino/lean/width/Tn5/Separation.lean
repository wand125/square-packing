import Tn5.SAT
import Tn5.Interior
import Mathlib.Analysis.LocallyConvex.Separation

/-! For disjoint interiors the separating functional also separates the
closed squares weakly. An algebraic rotation to an edge normal is in SAT. -/
noncomputable section
namespace Tn5
open Set
variable {A B : Sq}

private theorem seg {a b u v : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) : |a*u+b*v| ≤ 1/2 := by
  rw [abs_le] at hu hv ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu.1 ha,mul_le_mul_of_nonneg_left hv.1 hb]
  · linarith [mul_le_mul_of_nonneg_left hu.2 ha,mul_le_mul_of_nonneg_left hv.2 hb]

theorem square_convex (A : Sq) : Convex ℝ (Square A) := by
  rintro _ ⟨u,v,hu,hv,rfl⟩ _ ⟨x,y,hx,hy,rfl⟩ a b ha hb he
  refine ⟨a*u+b*x,a*v+b*y,seg hu hx ha hb he,seg hv hy ha hb he,?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination A.x*he
  · linear_combination A.y*he

theorem center_in (ha : A.Unit) : (A.x,A.y) ∈ interior (Square A) := by
  rw [mem_interior ha.1]
  simp [Sq.Inn]

private theorem linear_xy (f : StrongDual ℝ (ℝ × ℝ)) (x y : ℝ) :
    f (x,y) = x*f (1,0)+y*f (0,1) := by
  calc
    _ = f (x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ)) := by simp
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem axis_of_disjoint (ha : A.Unit) (hb : B.Unit)
    (hd : Disjoint (interior (Square A)) (interior (Square B))) : Sep A B := by
  obtain ⟨f,z,f1,f2⟩ := geometric_hahn_banach_open_open
    (square_convex A).interior isOpen_interior
    (square_convex B).interior isOpen_interior hd
  have hf := (f1 _ (center_in ha)).trans (f2 _ (center_in hb))
  rw [linear_xy f A.x A.y,linear_xy f B.x B.y] at hf
  let u := f (1,0)
  let v := f (0,1)
  have hn : 0 < u^2+v^2 := by
    by_contra! h
    have e : u=0 := by nlinarith [sq_nonneg v]
    have e' : v=0 := by nlinarith [sq_nonneg u]
    change A.x*u+A.y*v < B.x*u+B.y*v at hf
    rw [e,e'] at hf
    linarith
  have g1 : closure (interior (Square A)) ⊆ f ⁻¹' Iic z :=
    closure_minimal (fun p hp => (f1 p hp).le) (isClosed_Iic.preimage f.continuous)
  have g2 : closure (interior (Square B)) ⊆ f ⁻¹' Ici z :=
    closure_minimal (fun p hp => (f2 p hp).le) (isClosed_Ici.preimage f.continuous)
  rw [(square_convex A).closure_interior_eq_closure_of_nonempty_interior ⟨_,center_in ha⟩] at g1
  rw [(square_convex B).closure_interior_eq_closure_of_nonempty_interior ⟨_,center_in hb⟩] at g2
  obtain ⟨x,y,p,hp⟩ := support_min ha (-u) (-v)
  obtain ⟨i,j,w,hw⟩ := support_min hb u v
  rw [Sq.w_neg] at hp
  have ha' : f (x,y) ≤ z := g1 (subset_closure ((mem_square ha.1 (x,y)).mpr p))
  have hb' : z ≤ f (i,j) := g2 (subset_closure ((mem_square hb.1 (i,j)).mpr w))
  rw [linear_xy] at ha' hb'
  apply SAT.along ha hb hn
  change x*u+y*v ≤ z at ha'
  change z ≤ i*u+j*v at hb'
  unfold Along
  linarith only [ha',hb',hp,hw]

theorem disjoint_of_axis (ha : A.Unit) (hb : B.Unit) (hs : Sep A B) :
    Disjoint (interior (Square A)) (interior (Square B)) := by
  rw [disjoint_left]
  intro p hp hq
  exact hs.out ha hb ((mem_interior ha.1 p).mp hp).has ((mem_interior hb.1 p).mp hq)
end Tn5
