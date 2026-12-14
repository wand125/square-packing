import DomPacked

/-! A near-saturated section puts the start of its first exceptional interval
within the total slack of an integer. -/
noncomputable section
namespace Domino
open Set
variable {ι : Type} [Fintype ι] {W : ℝ} {t w : ι → ℝ}

theorem Packed.near_nat (p : Packed W t w) (full : W ≤ (∑ j, w j)+0.03)
    (i : ι) (wi : 0<w i) (before : ∀ j, t j<t i → w j=0 ∨ w j=1) :
    ∃ n : ℕ, n ≤ t i-w i/2 ∧ t i-w i/2 ≤ (n:ℝ)+0.03 := by
  classical
  let L := Finset.univ.filter fun j => t j<t i
  let R := Finset.univ.filter fun j => t i<t j
  obtain ⟨left,right⟩ := p.edges wi
  have c1 : ∑ j ∈ L, w j ≤ t i-w i/2 := by
    apply le_trans (p.capacity L left ?_) (by linarith)
    intro j hj x hx
    have cmp := (Finset.mem_filter.mp hj).2
    have ne : j ≠ i := by intro e;rw [e] at cmp;exact cmp.false
    have a := p.order (show 0<w j by linarith [hx.1,hx.2]) wi ne cmp.le
    exact ⟨(p.box j hx).1,hx.2.le.trans a⟩
  have c2 : ∑ j ∈ R, w j ≤ W-(t i+w i/2) := by
    apply p.capacity R right
    intro j hj x hx
    have cmp := (Finset.mem_filter.mp hj).2
    have ne : i ≠ j := by intro e;rw [e] at cmp;exact cmp.false
    have a := p.order wi (show 0<w j by linarith [hx.1,hx.2]) ne cmp.le
    exact ⟨a.trans hx.1.le,(p.box j hx).2⟩
  have e : (∑ j ∈ L, w j) + w i + (∑ j ∈ R, w j) = ∑ j, w j := by
    have point (j : ι) : (if t j<t i then w j else 0) + (if j=i then w i else 0) +
        (if t i<t j then w j else 0) = w j := by
      by_cases n : j=i
      · simp [n]
      rcases lt_trichotomy (t j) (t i) with lt|eq|gt
      · simp [n,lt,lt.not_gt]
      · have z : w j = 0 := by
          by_contra a
          have q := lt_of_le_of_ne (p.pos j) (Ne.symm a)
          linarith only [p.order q wi n eq.le,q,wi,eq]
        simp [n,z]
      simp [n,gt,gt.not_gt]
    have q := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
      (fun j _ => point j)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
      ←Finset.sum_filter (p:=fun j => t i<t j)] at q
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using q
  let J := L.filter (fun j => w j=1)
  have exact_count : ∑ j ∈ L, w j = (J.card:ℝ) := by
    have a := Finset.sum_congr (s₁:=L) (s₂:=L) rfl
      (fun j hj => show w j = if w j=1 then (1:ℝ) else 0 by
        rcases before j (Finset.mem_filter.mp hj).2 with z|z <;>simp [z])
    rwa [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at a
  exact ⟨J.card,exact_count.symm.trans_le c1,by linarith only [c2,e,full,exact_count]⟩

theorem same_cost {a b x t v : ℝ} (al : 0.28<a) (ah : a<1.06)
    (bl : 0.28<b) (bh : b<1.06) (p : |t-x|<0.08) (q : |v-x|<0.08)
    (i : ∃ n : ℕ, n ≤ t-a/2 ∧ t-a/2 ≤ (n:ℝ)+0.03)
    (j : ∃ n : ℕ, n ≤ v-b/2 ∧ v-b/2 ≤ (n:ℝ)+0.03) :
    |a-b|<0.38 := by
  obtain ⟨l,ll,lh⟩ := i
  obtain ⟨r,rl,rh⟩ := j
  obtain ⟨pl,ph⟩ := abs_lt.mp p
  obtain ⟨ql,qh⟩ := abs_lt.mp q
  have e : (l:ℝ) = r := by
    have i1 : (l:ℝ)<r+1 := by linarith
    have i2 : (r:ℝ)<l+1 := by linarith
    have i3 : l<r+1 := by exact_mod_cast i1
    have i4 : r<l+1 := by exact_mod_cast i2
    exact_mod_cast (show l=r by omega)
  rw [abs_lt]
  constructor <;>linarith

end Domino
