import DomInteger

/-! Use the left endpoint of the first central chord and the reflected
right endpoint of the second central chord. -/
noncomputable section
namespace Domino
variable {ι : Type} [Fintype ι] {W : ℝ} {t w : ι → ℝ}

def Anchor (x a : ℝ) : Prop :=
  0.28<a ∧ a<1.06 ∧ ∃ t : ℝ, |t-x| < 0.08 ∧
    ∃ n : ℕ, n ≤ t-a/2 ∧ t-a/2 ≤ (n:ℝ)+0.03

theorem Anchor.diff {x a b : ℝ} (u : Anchor x a) (v : Anchor x b) : |a-b|<0.38 := by
  obtain ⟨al,ah,t,p,i⟩ := u
  obtain ⟨bl,bh,r,q,j⟩ := v
  exact same_cost al ah bl bh p q i j

theorem Packed.anchors (p : Packed W t w) (full : W ≤ (∑ j, w j)+0.03)
    {i j : ι} (ne : i≠j) {x y : ℝ} (xy : x≤y)
    (wi : 0.28<w i) (ui : w i<1.06) (wj : 0.28<w j) (uj : w j<1.06)
    (ai : |t i-x| < 0.08) (aj : |t j-y| < 0.08)
    (ones : ∀ k, k≠i → k≠j → w k=0 ∨ w k=1) :
    Anchor x (w i) ∧ Anchor (W-y) (w j) := by
  have a : 0<w i := by linarith
  have b : 0<w j := by linarith
  have order : t i≤t j := by
    by_contra! bad
    linarith only [p.order b a ne.symm bad.le,wi,wj,(abs_lt.mp ai).2,(abs_lt.mp aj).1,xy]
  refine ⟨⟨wi,ui,t i,ai,p.near_nat full i a ?_⟩,
    ⟨wj,uj,W-t j,?_,p.reflect.near_nat full j b ?_⟩⟩
  · intro k h
    exact ones k (by rintro rfl;linarith) (by rintro rfl;linarith)
  · rw [show W-t j-(W-y)= -(t j-y) by ring,abs_neg]
    exact aj
  intro k h
  exact ones k (by rintro rfl;linarith) (by rintro rfl;linarith)

theorem impossible_counts {m l h : ℕ} {x y a b c d : ℝ}
    (count : l+h+2=2*m+1) (pa : Anchor x a) (pb : Anchor x b)
    (pc : Anchor y c) (pd : Anchor y d)
    (lo : (l:ℝ)+a+c ≤ W) (hi : (h:ℝ)+b+d ≤ W)
    (low : W ≤ (l:ℝ)+a+c+0.03) (high : W ≤ (h:ℝ)+b+d+0.03) : False := by
  obtain ⟨ac,ad⟩ := abs_lt.mp (pa.diff pb)
  obtain ⟨bc,bd⟩ := abs_lt.mp (pc.diff pd)
  have i1 : (l:ℝ)<h+1 := by linarith
  have i2 : (h:ℝ)<l+1 := by linarith
  have i3 : l<h+1 := by exact_mod_cast i1
  have i4 : h<l+1 := by exact_mod_cast i2
  omega
end Domino
