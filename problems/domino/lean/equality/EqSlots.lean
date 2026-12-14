import EqDivide
import EqFreeBase

noncomputable section
namespace Domino.Equal
open Tn5
variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ} {m k : ℕ}

/-- The center coordinates of all cells in the lower row. -/
structure LowerSlot (Z : ℝ) (k : ℕ) (r : Fin m) (A : Sq) : Prop where
  axis : A.s = 0
  col : A.x = Free.column Z k r + 1/2
  low : A.y ≤ cut
  touch : r.val+1=k ∨ r.val=k → A.y=1/2

theorem slots (f : Family W Z S) (hz : 1+Real.sqrt 2 < Z)
    (zH : Z ≤ 5*Real.sqrt 2/2-1) (width : W = (m:ℝ)+gap Z)
    (lo : (lowerSet S cut).card=m) (hi : (upperSet S (Z-cut)).card=m)
    (j : ι) (can : (S j).y = Z/2) (x : (S j).x=k+gap Z/2) (r : Fin m) :
    ∃ i, LowerSlot Z k r (S i) := by
  obtain ⟨L,R,n,tot,lp,rp,l,u⟩ := divide f hz zH width lo hi j can x
  by_cases h : r.val < k
  · obtain ⟨i,hi,xi⟩ := l.filled (r.val+1) (by omega) (by omega)
    obtain ⟨axis,t,_,_,ex,near⟩ := l.tiles i hi
    have num : t=r.val+1 := by exact_mod_cast ex.symm.trans xi
    refine ⟨i,axis,?_,lp i hi,fun nearGap => near (by omega) zero_lt_one⟩
    rw [Free.column,if_pos h]
    push_cast at xi
    linarith only [xi]
  obtain ⟨i,hi,xi⟩ := u.filled (m-r.val) (by omega) (by omega)
  obtain ⟨axis,t,_,_,ex,near⟩ := u.tiles i hi
  have num : t=m-r.val := by exact_mod_cast ex.symm.trans xi
  simp only [Sq.mirror,neg_eq_zero] at axis xi near
  refine ⟨i,axis,?_,rp i hi,fun nearGap => near (by omega) zero_lt_one⟩
  rw [Free.column,if_neg h]
  rw [Nat.cast_sub r.isLt.le] at xi
  unfold gap at width
  unfold Build.gap
  linarith only [xi,width]

theorem upper_slots (f : Family W Z S) (hz : 1+Real.sqrt 2 < Z)
    (zH : Z ≤ 5*Real.sqrt 2/2-1) (width : W = (m:ℝ)+gap Z)
    (lo : (lowerSet S cut).card=m) (hi : (upperSet S (Z-cut)).card=m)
    (j : ι) (can : (S j).y = Z/2) (x : (S j).x=k+gap Z/2) (r : Fin m) :
    ∃ i, LowerSlot Z k r (upAt Z (S i)) := by
  have lower : lowerSet (fun i => upAt Z (S i)) cut = upperSet S (Z-cut) := by
    ext i
    simp only [lowerSet,upperSet,Finset.mem_filter,Finset.mem_univ,true_and,upAt]
    constructor <;> intro <;> linarith
  have upper : upperSet (fun i => upAt Z (S i)) (Z-cut) = lowerSet S cut := by
    ext i
    simp only [lowerSet,upperSet,Finset.mem_filter,Finset.mem_univ,true_and,upAt]
    constructor <;> intro <;> linarith
  exact slots (upAt_frame f) hz zH width (by rw [lower,hi]) (by rw [upper,lo]) j
    (by change Z-(S j).y=Z/2;linarith) x r

end Domino.Equal
