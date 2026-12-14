import EqOpposite

/-! Equality along one prefix of a row, with the local equality criterion as a premise. -/
noncomputable section
namespace Domino.Equal
open Tn5
variable {ι : Type} {S : ι → Sq} {W Z : ℝ}

def RowCriterion : Prop :=
  ∀ {A : Sq} {u v : ℝ}, A.Unit → A.h ≤ A.y → A.y ≤ cut → 0 ≤ v →
    (A.y = cut → |A.s| ≠ A.c) →
    1+Fpot u-Fpot v = A.w 1 v + A.w 1 u + (u-v)*(A.y-1) →
    A.s=0 ∧ v=0 ∧ 0≤u ∧ (0<u → A.y=1/2)

structure Segment (S : ι → Sq) (L : Finset ι) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  tiles : ∀ i ∈ L, (S i).s=0 ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ L.card ∧
    (S i).x+1/2 = k ∧ (k=L.card → 0<u → (S i).y=1/2)
  filled : ∀ k : ℕ, 1 ≤ k → k ≤ L.card → ∃ i ∈ L, (S i).x+1/2 = k

theorem axis_square {A : Sq} (ha : A.Unit) (h : A.s = 0) : A.c=1 ∧ A.h=1/2 := by
  have e : A.c=1 := by nlinarith only [ha.1,ha.c_pos,h]
  exact ⟨e,by norm_num [Sq.h,e,h]⟩

theorem sector (f : Family W Z S) (hz : 1+Real.sqrt 2 ≤ Z)
    (zH : Z ≤ 5*Real.sqrt 2/2-1) (crit : RowCriterion)
    (noY : ∀ i, (S i).y=cut → |(S i).s|≠(S i).c)
    (L : Finset ι) (j : ι) (hj : (S j).y ≤ Z/2) (outside : j ∉ L)
    (prefix_ok : ∀ i ∈ L, (S i).y ≤ cut ∧ (S i).x ≤ (S j).x) :
    ∃ t : ℝ, (L.card : ℝ) + (S j).w 1 t - t*((S j).y - 1) + Fpot t ≤ (S j).x ∧
      ((L.card : ℝ) + (S j).w 1 t - t*((S j).y - 1) + Fpot t = (S j).x →
        Segment S L t) ∧ (t=0 ∨ L.Nonempty) := by
  classical
  induction L using Finset.strongInductionOn generalizing j with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with hempty|hne
    · refine ⟨0,?_,?_,Or.inl rfl⟩
      · rw [hempty,Finset.card_empty,Nat.cast_zero,(f.unit j).w1,Fpot_zero]
        linarith only [(f.inside j).1]
      intro _
      rw [hempty]
      exact ⟨le_rfl,by simp,by simp;omega⟩
    obtain ⟨i,hi,far⟩ := L.exists_max_image (fun z => (S z).x) hne
    have ne : i ≠ j := by rintro rfl; exact outside hi
    obtain ⟨ey,ex⟩ := prefix_ok i hi
    have ey' : (S i).y ≤ Z/2 := by linarith only [ey,cut_range.2,hz,rtRange.1]
    have earlier : ∀ k ∈ L.erase i, (S k).y ≤ cut ∧ (S k).x ≤ (S i).x := by
      intro k hk
      have kin := (Finset.mem_erase.mp hk).2
      exact ⟨(prefix_ok k kin).1,far k kin⟩
    obtain ⟨s,hs,exactPrev,_⟩ := ih (L.erase i) (Finset.erase_ssubset hi) i ey'
      (Finset.notMem_erase _ _) earlier
    have gap := gap_strip zH ((f.unit i).h_lo.trans (f.inside i).2.2.1) ey'
      ((f.unit j).h_lo.trans (f.inside j).2.2.1) hj
    obtain ⟨t,st⟩ := slope (f.unit i) (f.unit j) (f.sep i j ne) gap ex
    have budget := row (f.unit i) (f.inside i).2.2.1 ey s t
    have count : ((L.erase i).card : ℝ) + 1 = (L.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hi

    unfold Along at st
    refine ⟨t,by linarith only [budget,hs,st,count],?_,Or.inr hne⟩
    intro tight
    have prev := exactPrev (by linarith only [budget,hs,st,count,tight])
    obtain ⟨e,s0,t0,touch⟩ := crit (u:=t) (f.unit i) (f.inside i).2.2.1 ey prev.nonneg
      (noY i) (by linarith only [budget,hs,st,count,tight])
    have x : (S i).x+1/2=(L.card:ℝ) := by
      rw [s0,Fpot_zero,(f.unit i).w1,(axis_square (f.unit i) e).2] at hs budget
      linarith only [budget,hs,st,count,tight]
    have num := Finset.card_erase_add_one hi
    refine ⟨t0,?_,?_⟩
    · intro q hq
      by_cases h : q = i
      · subst q
        exact ⟨e,L.card,by omega,le_rfl,x,fun _ => touch⟩
      obtain ⟨eq,k,kp,ks,ex,_⟩ := prev.tiles q (Finset.mem_erase.mpr ⟨h,hq⟩)
      exact ⟨eq,k,kp,by omega,ex,by intro; omega⟩
    intro k kp ks
    rcases ks.eq_or_lt with eq|lt
    · exact ⟨i,hi,by rw [eq];exact x⟩
    obtain ⟨q,hq,xq⟩ := prev.filled k kp (by omega)
    exact ⟨q,(Finset.mem_erase.mp hq).2,xq⟩

end Domino.Equal
