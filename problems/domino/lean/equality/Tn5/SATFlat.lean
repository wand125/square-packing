import Tn5.Width
noncomputable section
namespace Tn5
variable {A B : Sq} {u v a b : ℝ}

theorem Along.scale (h : Along A B u v) {d : ℝ} (hd : 0 ≤ d) : Along A B (d*u) (d*v) := by
  unfold Along at *
  rw [Sq.w_mul _ _ _ hd,Sq.w_mul _ _ _ hd]
  linear_combination mul_le_mul_of_nonneg_left h hd

theorem Along.unscale {d : ℝ} (h : Along A B (d*u) (d*v)) (hd : 0 < d) :
    Along A B u v := by
  unfold Along at *
  rw [Sq.w_mul _ _ _ hd.le,Sq.w_mul _ _ _ hd.le] at h
  apply le_of_mul_le_mul_left _ hd
  linear_combination h

namespace SAT

def f (A : Sq) (u v : ℝ) := A.c*u+A.s*v
def g (A : Sq) (u v : ℝ) := A.c*v-A.s*u
def Flat (A : Sq) (u v : ℝ) : Prop := f A u v = 0 ∨ g A u v = 0

theorem axis_scale (h : A.Axis a b) {d : ℝ} (hu : u=d*a) (hv : v=d*b)
    (hn : 0 < u^2+v^2) (hs : Along A B u v) : Sep A B := by
  rcases lt_trichotomy 0 d with hd|hd|hd
  · rw [hu,hv] at hs
    exact ⟨a,b,.inl h,hs.unscale hd⟩
  · rw [hu,hv,← hd] at hn
    norm_num at hn
  · rw [show u= -d*(-a) by linarith,show v= -d*(-b) by linarith] at hs
    exact ⟨-a,-b,.inl h.neg,hs.unscale (neg_pos.mpr hd)⟩

theorem flat (ha : A.Unit) (hn : 0 < u^2+v^2) (hs : Along A B u v)
    (hf : Flat A u v) : Sep A B := by
  rcases hf with h|h
  · unfold f at h
    apply axis_scale (a:= -A.s) (b:=A.c) (d:=g A u v) (.inr (.inl ⟨rfl,rfl⟩)) _ _ hn hs
    · unfold g; linear_combination A.c*h-u*ha.1
    · unfold g; linear_combination A.s*h-v*ha.1
  · unfold g at h
    apply axis_scale (a:= A.c) (b:=A.s) (d:=f A u v) (.inl ⟨rfl,rfl⟩) _ _ hn hs
    · unfold f; linear_combination -A.s*h-u*ha.1
    · unfold f; linear_combination A.c*h-v*ha.1

theorem flatEither (ha : A.Unit) (hb : B.Unit) (hn : 0 < u^2+v^2)
    (hs : Along A B u v) (hf : Flat A u v ∨ Flat B u v) : Sep A B := by
  rcases hf with h|h
  · exact flat ha hn hs h
  · have hh : Flat B (-u) (-v) := by
      unfold Flat f g at *
      rcases h with h|h
      · left;linarith
      · right;linarith
    exact (flat hb (by simpa only [neg_sq] using hn) hs.rev hh).symm
end SAT
end Tn5
