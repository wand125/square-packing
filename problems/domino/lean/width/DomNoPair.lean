import DomPairLines

noncomputable section
namespace Domino
open Tn5
variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ} {m : ℕ}

private theorem pair_slack {a b c d l h : ℝ}
    (count : l+h+2=2*(m:ℝ)+1) (zH : Z≤4-Real.sqrt 2)
    (narrow : W ≤ (m:ℝ)+2+Real.sqrt 2-Z)
    (lo : l+a+c≤W) (hi : h+b+d≤W)
    (ab : 6*Real.sqrt 2-2-2*Z ≤ a+b) (cd : 6*Real.sqrt 2-2-2*Z ≤ c+d) :
    W ≤ l+a+c+0.03 ∧ W ≤ h+b+d+0.03 ∧
      a+b ≤ 7-4*Real.sqrt 2 ∧ c+d ≤ 7-4*Real.sqrt 2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [count,zH,narrow,lo,hi,ab,cd,rtRange.1]

theorem no_pair (f : Family W Z S) (twin : TwinBound) (small : TwinSmall) (steep : TwinSteep)
    (zH : Z ≤ 4-Real.sqrt 2) (narrow : W ≤ (m:ℝ)+2+Real.sqrt 2-Z)
    (lo : ∑ k, asPay (S k) Z (S k).y ≤ W)
    (hi : ∑ k, asPay (S k) Z (Z-(S k).y) ≤ W)
    (count : (nearFloor S).card+(nearCeil S Z).card+2=2*m+1)
    (size : (betweenRows S Z).card=2) : False := by
  classical
  obtain ⟨i,j,ne,xy,both⟩ :
      ∃ i j : ι, i≠j ∧ (S i).x≤(S j).x ∧ betweenRows S Z = {i,j} := by
    obtain ⟨i,j,ne,q⟩ := Finset.card_eq_two.mp size
    rcases le_total (S i).x (S j).x with le|le
    · exact ⟨i,j,ne,le,q⟩
    exact ⟨j,i,ne.symm,le,by rw [q,Finset.pair_comm]⟩
  have ml (k) : middle (S k) Z (S k).y ↔ k=i ∨ k=j := by
    change middle (S k) Z (S k).y ↔ _
    have eq : k ∈ betweenRows S Z ↔ k=i ∨ k=j := by rw [both];simp
    simpa only [betweenRows,Finset.mem_filter,Finset.mem_univ,true_and,middle] using eq
  have rev (k) : middle (S k) Z (Z-(S k).y) ↔ middle (S k) Z (S k).y := by
    unfold middle
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;>linarith
  have mh (k) : middle (S k) Z (Z-(S k).y) ↔ k=i ∨ k=j := (rev k).trans (ml k)
  have el := pair_sum (z:=fun k => (S k).y) ne ml
  have eh := pair_sum (z:=fun k => Z-(S k).y) ne mh
  have high : (Finset.univ.filter fun k => Z-(S k).y ≤ cut' (S k)) = nearCeil S Z := by
    ext k
    simp only [nearCeil,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor <;> intro <;> linarith
  rw [high] at eh
  rw [el] at lo
  rw [eh] at hi
  have cast : ((nearFloor S).card:ℝ)+(nearCeil S Z).card+2=2*(m:ℝ)+1 := by exact_mod_cast count
  have mi := (ml i).mpr (Or.inl rfl)
  have mj := (ml j).mpr (Or.inr rfl)
  obtain ⟨l,h,bi,bj⟩ := pair_slack cast zH narrow lo hi
    (twin (f.unit i) mi.1 mi.2 zH) (twin (f.unit j) mj.1 mj.2 zH)
  have angle (k) (mk : middle (S k) Z (S k).y) : 0.73*(S k).c < |(S k).s| := by
    by_contra! low
    have q := small (f.unit k) mk.1 mk.2 zH low
    rcases (ml k).mp mk with e|e
    · subst k; exact bi.not_gt q
    subst k; exact bj.not_gt q
  obtain ⟨a,c⟩ := anchored_chords f steep zH (z:=fun k => (S k).y)
    (Y:=D) (fun k => (f.inside k).2.2.1) (fun _ => rfl) ne xy ml angle
    (by rw [el]; exact l)
  obtain ⟨b,d⟩ := anchored_chords f steep zH (z:=fun k => Z-(S k).y)
    (Y:=Z-D) (fun k => by linarith [(f.inside k).2.2.2])
    (fun k => by rw [show Z-D-(S k).y = -(D-(Z-(S k).y)) by ring,abs_neg])
    ne xy mh (fun k hk => angle k ((rev k).mp hk)) (by rw [eh]; exact h)
  exact impossible_counts count a b c d lo hi l h
end Domino
