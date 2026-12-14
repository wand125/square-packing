import EqAtCenter

/-! Ruling out a 45-degree tile at the exact band threshold by using the opposite section. -/
noncomputable section
namespace Domino.Equal
open Tn5 Set MeasureTheory

private theorem tilted_chord {A : Sq} {w Y : ℝ} (u : A.Unit) (pos : 0 < w) (axis : A.c*w ≤ 1)
    (fit : 2*|Y-A.y| ≤ A.c+|A.s|-2*A.c*|A.s| *w) (z : A.s ≠ 0) :
    ∃ t : ℝ, ∀ x ∈ Set.Ioo (t-w/2) (t+w/2), A.Inn x Y := by
  obtain ⟨t,a,b⟩ := center_signed u pos axis fit
  refine ⟨A.x+t,?_⟩
  intro x hx
  have i : |x-A.x-t| < w/2 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  constructor
  · rw [show A.c*(x-A.x)+A.s*(Y-A.y)=A.c*t+A.s*(Y-A.y)+A.c*(x-A.x-t) by ring]
    exact axis_strict (by rwa [abs_of_nonneg u.c_nonneg]) u.c_pos.ne' i
  rw [show A.c*(Y-A.y)-A.s*(x-A.x)=A.c*(Y-A.y)-A.s*t+(-A.s)*(x-A.x-t) by ring]
  exact axis_strict (by rwa [abs_neg]) (neg_ne_zero.mpr z) i


variable {ι : Type} [Fintype ι] {S : ι → Sq} {W Z : ℝ} {m : ℕ}

private theorem capacity (f : Family W Z S) (w0 : 0 ≤ W) {Y : ℝ}
    (w : ι → ℝ) (pos : ∀ i, 0 ≤ w i)
    (cuts : ∀ i, ∃ t : ℝ, ∀ x ∈ Ioo (t-w i/2) (t+w i/2), (S i).Inn x Y) :
    ∑ i, w i ≤ W := by
  choose t hc using cuts
  let I := fun i => longIval (t i) (w i)
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ι))) I := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x xi xj
    exact (f.sep i j ne).out (f.unit i) (f.unit j) (hc i x xi).has (hc j x xj)
  have eq : volume.real (⋃ i ∈ (Finset.univ : Finset (ι)), I i) = ∑ i, w i := by
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
      (fun i _ => by unfold I longIval; rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold I longIval
    rw [Real.volume_real_Ioo_of_le (by linarith [pos i])]
    ring
  have sub : (⋃ i ∈ (Finset.univ : Finset (ι)), I i) ⊆ Icc 0 (W) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hx
    have m := (hc i x hi).has
    have a1 := m.bound (f.unit i) (-1) (-0)
    have a2 := m.bound (f.unit i) 1 0
    rw [Sq.w_neg,(f.unit i).w1] at a1
    rw [(f.unit i).w1] at a2
    exact ⟨by linarith only [a1,(f.inside i).1],by linarith only [a2,(f.inside i).2.1]⟩
  have u := measureReal_mono (μ:=volume) sub (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
  rw [eq,Real.volume_real_Icc_of_le w0,sub_zero] at u
  exact u


private theorem opposite_chord {A : Sq} (u : A.Unit)
    (hz : 1+Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (y : A.y = cut) (tilt : |A.s| = A.c) :
    ∃ t : ℝ, ∀ x ∈ Ioo (t-0.4/2) (t+0.4/2), A.Inn x (Z-D) := by
  have n : A.s ≠ 0 := by
    intro hn
    rw [hn,abs_zero] at tilt
    exact u.c_pos.ne tilt
  have r : 0 ≤ Z-D-A.y := by
    rw [y,cut,D]
    linarith [rtRange.2]
  have h : |Z-D-A.y| ≤ 1/2 := by
    rw [abs_of_nonneg r,y,cut,D]
    linarith
  exact tilted_chord u (by norm_num) (by linarith [u.c_le])
    (width_ineq u h (by linarith [rtRange.1])) n


private theorem central_chord {A : Sq} (u : A.Unit)
    (hz : 1+Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1) (y : A.y = Z/2) :
    ∃ t : ℝ, ∀ x ∈ Ioo (t-0.7/2) (t+0.7/2), A.Inn x (Z-D) := by
  have r : 0 ≤ Z-D-A.y := by
    rw [y,D]
    linarith [rtRange.2]
  have h : |Z-D-A.y| < 1/2 := by
    rw [abs_of_nonneg r,y,D]
    linarith [rtRange.2]
  exact chord u (by norm_num) (by linarith [u.c_le]) (width_ineq u h.le
    (by rw [abs_of_nonneg r,y,D];linarith [rtRange.1])) h

theorem no_threshold (f : Family W Z S) (hz : 1+Real.sqrt 2 < Z)
    (zH : Z ≤ 5*Real.sqrt 2/2-1) (width : W = (m:ℝ)+gap Z)
    (hi : (upperSet S (Z-cut)).card=m) (j : ι) (cy : (S j).y=Z/2)
    (i : ι) (b : (S i).y = cut) : |(S i).s| ≠ (S i).c := by
  classical
  intro tilt
  have nd : cut < Z/2 := by linarith [cut_range.2,rtRange.1]
  have ne : j ≠ i := by
    rintro rfl
    linarith
  let w := fun k => (if Z-cut ≤ (S k).y then (1:ℝ) else 0) +
    (if k=j then 0.7 else 0) + (if k=i then 0.4 else 0)
  have cap : ∑ k, w k ≤ W := by
    have w0 : 0 ≤ W := by
      linarith only [(f.inside i).1,(f.inside i).2.1,(f.unit i).h_lo]
    apply capacity f w0 (Y := Z-D) w
    · intro k
      unfold w
      split_ifs <;> norm_num
    intro k
    by_cases kj : k = j
    · subst k
      have no : ¬ Z-cut ≤ (S j).y := by linarith
      simpa only [w,if_neg no,if_neg ne,if_pos rfl,zero_add,add_zero] using
        central_chord (f.unit j) hz zH cy
    by_cases ki : k = i
    · subst k
      have no : ¬ Z-cut ≤ (S i).y := by linarith
      simpa only [w,if_neg no,if_neg kj,if_pos rfl,zero_add] using
        opposite_chord (f.unit i) hz zH b tilt
    simp only [w,if_neg kj,if_neg ki,add_zero]
    split_ifs with upper
    · have lo : (S k).h ≤ Z-(S k).y := by linarith [(f.inside k).2.2.2]
      have high : Z-(S k).y ≤ cut := by linarith
      have e : |Z-D-(S k).y| = |D-(Z-(S k).y)| := by
        rw [show Z-D-(S k).y = -(D-(Z-(S k).y)) by ring,abs_neg]
      apply chord (f.unit k) zero_lt_one (by simpa using (f.unit k).c_le)
      · rw [e]
        exact wall_ineq (f.unit k) lo high
      rw [e]
      exact wall_safe (f.unit k) lo high
    exact ⟨0,fun x h => by exfalso;linarith [h.1,h.2]⟩
  unfold w at cap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one] at cap
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at cap
  change ((upperSet S (Z-cut)).card:ℝ) + 0.7 + 0.4 ≤ W at cap
  rw [hi] at cap
  unfold gap at width
  linarith only [width,hz,cap]

end Domino.Equal
