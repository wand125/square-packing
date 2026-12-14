import DomAnchors
import DomSteep

noncomputable section
namespace Domino
open Tn5 Set
variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z Y : ℝ} {z : ι → ℝ} {i j : ι}

def middle (A : Sq) (Z y : ℝ) := cut' A < y ∧ y < Z-cut' A

theorem middle.pay {A : Sq} {y : ℝ} (h : middle A Z y) : asPay A Z y=clip A (y-D) := by
  rw [asPay,if_neg h.1.not_ge,if_pos h.2]

theorem pair_sum (ne : i≠j) (m : ∀ k, middle (S k) Z (z k) ↔ k=i ∨ k=j) :
    ∑ k, asPay (S k) Z (z k) =
      ((Finset.univ.filter fun k => z k ≤ cut' (S k)).card:ℝ) +
      clip (S i) (z i-D) + clip (S j) (z j-D) := by
  classical
  have point (k : ι) : asPay (S k) Z (z k) =
      (if z k ≤ cut' (S k) then (1:ℝ) else 0) +
      (if k=i then clip (S i) (z i-D) else 0) + (if k=j then clip (S j) (z j-D) else 0) := by
    by_cases a : k=i
    · subst k
      have h := (m i).mpr (Or.inl rfl)
      rw [h.pay,if_neg h.1.not_ge,if_pos rfl,if_neg ne,zero_add,add_zero]
    by_cases b : k=j
    · subst k
      have h := (m j).mpr (Or.inr rfl)
      rw [h.pay,if_neg h.1.not_ge,if_neg a,if_pos rfl,zero_add,zero_add]
    rw [if_neg a,if_neg b,add_zero,add_zero]
    have no : ¬middle (S k) Z (z k) := fun h => (m k).mp h |>.elim a b
    unfold middle at no
    unfold asPay
    split_ifs <;> first | exact rfl | grind
  have e := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun k _ => point k)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at e
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using e

private theorem packed_one (steep : TwinSteep) (maxZ : Z≤4-Real.sqrt 2)
    {A : Sq} (u : A.Unit) {y : ℝ} (lo : A.h ≤ y)
    (d : |Y-A.y|=|D-y|) (sl : middle A Z y → 0.73*A.c < |A.s|) :
    ∃ t, (∀ x ∈ Ioo (t-asPay A Z y/2) (t+asPay A Z y/2), A.Inn x Y) ∧
      (middle A Z y → 0.28<asPay A Z y ∧ asPay A Z y<1.06 ∧ |t-A.x|<0.08) := by
  by_cases h : middle A Z y
  · obtain ⟨up,q,e,_⟩ := steep u h.1 h.2 maxZ (sl h)
    have d' : |Y-A.y| = y-D := by
      rw [d,abs_of_nonpos (show D-y ≤ 0 by unfold D;linarith [h.1,(cut'_bounds A).1,cut_range.1,rtRange.2])]
      ring
    have l : 0.207 < |Y-A.y| := by
      rw [d']
      have t := (cut'_bounds A).1.trans_lt h.1
      unfold cut at t
      linarith [rtRange.1]
    have r : |Y-A.y| < 0.551 := by
      rw [d']
      have t := (cut'_bounds A).1
      unfold cut D at t
      unfold D
      linarith [rtRange.1,h.2]
    obtain ⟨a,b,t,c,cuts⟩ := steep_middle u (sl h) up q l r (clip_nonneg A (y-D)) (by rw [d'];exact e)
    rw [h.pay]
    exact ⟨t,cuts,fun _ => ⟨a,b,c⟩⟩
  obtain ⟨t,k⟩ := (generalEstimate u maxZ lo d).2
  exact ⟨t,k,fun a => (h a).elim⟩

theorem anchored_chords (f : Family W Z S) (steep : TwinSteep)
    (maxZ : Z≤4-Real.sqrt 2) (lo : ∀ k, (S k).h ≤ z k)
    (d : ∀ k, |Y-(S k).y|=|D-z k|)
    (ne : i≠j) (xy : (S i).x ≤ (S j).x)
    (m : ∀ k, middle (S k) Z (z k) ↔ k=i ∨ k=j)
    (sl : ∀ k, middle (S k) Z (z k) → 0.73*(S k).c < |(S k).s|)
    (full : W ≤ (∑ k, asPay (S k) Z (z k))+0.03) :
    Anchor (S i).x (clip (S i) (z i-D)) ∧ Anchor (W-(S j).x) (clip (S j) (z j-D)) := by
  choose t h g using fun k => packed_one steep maxZ (f.unit k) (lo k) (d k) (sl k)
  have p := packed_of_cut (w:=fun k => asPay (S k) Z (z k)) f
    (fun k => (generalEstimate (f.unit k) maxZ (lo k) (d k)).1) h
  have mi := (m i).mpr (Or.inl rfl)
  have mj := (m j).mpr (Or.inr rfl)
  obtain ⟨wi,ui,ai⟩ := g i mi
  obtain ⟨wj,uj,aj⟩ := g j mj
  rw [←mi.pay,←mj.pay]
  apply p.anchors full ne xy wi ui wj uj ai aj
  intro k a b
  have no : ¬middle (S k) Z (z k) := fun q => ((m k).mp q).elim a b
  unfold middle at no
  unfold asPay
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | grind
end Domino
