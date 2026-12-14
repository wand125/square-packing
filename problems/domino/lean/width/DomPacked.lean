import DomFamily
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Finite disjoint horizontal intervals and the prefix to the left of a marked one. -/
noncomputable section
namespace Domino
open Set MeasureTheory Tn5
variable {ι : Type} {S : ι → Sq} {W Z Y : ℝ} {t w : ι → ℝ}

structure Packed (W : ℝ) (t w : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  box : ∀ i, Ioo (t i-w i/2) (t i+w i/2) ⊆ Icc 0 W
  sep : ∀ i j, i≠j → Disjoint (Ioo (t i-w i/2) (t i+w i/2)) (Ioo (t j-w j/2) (t j+w j/2))

theorem packed_of_cut (f : Family W Z S) (pos : ∀ i, 0 ≤ w i)
    (cuts : ∀ i, ∀ x ∈ Ioo (t i-w i/2) (t i+w i/2), (S i).Inn x Y) :
    Packed W t w := by
  refine ⟨pos,?_,?_⟩
  · intro i x hx
    have m := (cuts i x hx).has
    have a1 := m.bound (f.unit i) (-1) (-0)
    have a2 := m.bound (f.unit i) 1 0
    rw [Sq.w_neg,(f.unit i).w1] at a1
    rw [(f.unit i).w1] at a2
    exact ⟨by linarith only [a1,(f.inside i).1],by linarith only [a2,(f.inside i).2.1]⟩
  intro i j ne
  exact disjoint_left.mpr fun _ xi xj =>
    (f.sep i j ne).out (f.unit i) (f.unit j) (cuts i _ xi).has (cuts j _ xj)

theorem Packed.reflect (p : Packed W t w) : Packed W (fun i => W-t i) w := by
  have reflect_iff (i : ι) (x : ℝ) :
      x ∈ Ioo (W-t i-w i/2) (W-t i+w i/2) → W-x ∈ Ioo (t i-w i/2) (t i+w i/2) :=
    fun h => ⟨by linarith [h.2],by linarith [h.1]⟩
  refine ⟨p.pos,?_,?_⟩
  · intro i x h
    obtain ⟨a,b⟩ := p.box i (reflect_iff i x h)
    exact ⟨by linarith,by linarith⟩
  intro i j ne
  exact disjoint_left.mpr fun x h k => disjoint_left.mp (p.sep i j ne)
    (reflect_iff i x h) (reflect_iff j x k)

theorem Packed.capacity (p : Packed W t w) (L : Finset ι) {a b : ℝ} (ab : a ≤ b)
    (inside : ∀ i ∈ L, Ioo (t i-w i/2) (t i+w i/2) ⊆ Icc a b) :
    ∑ i ∈ L, w i ≤ b-a := by
  let I := fun i => Ioo (t i-w i/2) (t i+w i/2)
  have hd : Set.PairwiseDisjoint (↑L : Set ι) I := by
    intro i _ j _ ne
    exact p.sep i j ne
  have eq : volume.real (⋃ i ∈ L, I i) = ∑ i ∈ L, w i := by
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
      (fun i _ => by unfold I; rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold I
    rw [Real.volume_real_Ioo_of_le (by linarith [p.pos i])]
    ring
  have sub : (⋃ i ∈ L, I i) ⊆ Icc a b := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := Set.mem_iUnion₂.mp hx
    exact inside i hi xi
  have u := measureReal_mono (μ:=volume) sub (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
  rw [eq,Real.volume_real_Icc_of_le ab] at u
  exact u

theorem Packed.edges (p : Packed W t w) {i : ι} (h : 0 < w i) :
    0 ≤ t i-w i/2 ∧ t i+w i/2 ≤ W := by
  have lo : t i-w i/2 < t i+w i/2 := by linarith
  have sub := closure_minimal (p.box i) isClosed_Icc
  rw [closure_Ioo lo.ne] at sub
  exact ⟨(sub (left_mem_Icc.mpr lo.le)).1,(sub (right_mem_Icc.mpr lo.le)).2⟩

theorem Packed.order (p : Packed W t w) {i j : ι} (wi : 0<w i) (wj : 0<w j)
    (ne : i≠j) (h : t i ≤ t j) : t i+w i/2 ≤ t j-w j/2 := by
  by_contra! bad
  let l := max (t i-w i/2) (t j-w j/2)
  let r := min (t i+w i/2) (t j+w j/2)
  have lt : l<r := max_lt (lt_min (by linarith) (by linarith))
    (lt_min bad (by linarith))
  obtain ⟨x,hx,hx'⟩ := exists_between lt
  obtain ⟨ai,aj⟩ := max_lt_iff.mp hx
  obtain ⟨bi,bj⟩ := lt_min_iff.mp hx'
  exact disjoint_left.mp (p.sep i j ne) ⟨ai,bi⟩ ⟨aj,bj⟩

end Domino
