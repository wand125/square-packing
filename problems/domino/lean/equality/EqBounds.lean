import EqSlots

noncomputable section
namespace Domino.Equal
open Tn5
variable {ι : Type} {S : ι → Sq} {W Z : ℝ} {m k : ℕ}

private theorem same_column (f : Family W Z S) (hz : 1+Real.sqrt 2 < Z)
    (r : Fin m) (l h : ι) (lo : LowerSlot Z k r (S l))
    (hi : LowerSlot Z k r (upAt Z (S h))) : (S l).y+1 ≤ (S h).y := by
  have sy : Z-(S h).y ≤ cut := hi.low
  have lt : (S l).y < (S h).y := by linarith [lo.low,cut_range.2,rtRange.1]
  have neq : l ≠ h := by intro n; rw [n] at lt; exact lt.false
  have ax : (S h).s=0 := by simpa only [upAt,neg_eq_zero] using hi.axis
  have xh : (S h).x=Free.column Z k r+1/2 := hi.col
  have ex := lo.col.trans xh.symm
  let y := ((S l).y+(S h).y)/2
  by_contra! bad
  have mid (i : ι) (axis : (S i).s = 0) (x : (S i).x = (S h).x)
      (good : |y-(S i).y| < 1/2) : (S i).Inn (S h).x y := by
    have c := (axis_square (f.unit i) axis).1
    simp only [Sq.Inn,c,axis,x,mul_zero,one_mul,zero_mul,sub_self,add_zero,sub_zero,abs_zero]
    exact ⟨by norm_num,good⟩
  exact (f.sep l h neq).out (f.unit l) (f.unit h)
    (mid l lo.axis ex (by rw [abs_lt];unfold y;constructor <;>linarith)).has
    (mid h ax rfl (by rw [abs_lt];unfold y;constructor <;>linarith))

theorem allowed (f : Family W Z S) (hz : 1+Real.sqrt 2 < Z)
    (kl : 1 ≤ k) (kr : k < m) (p q : Fin m → ι)
    (lo : ∀ r, LowerSlot Z k r (S (p r)))
    (hi : ∀ r, LowerSlot Z k r (upAt Z (S (q r)))) :
    Free.Allowed Z k (fun r => (S (p r)).y-1/2) (fun r => Z-(S (q r)).y-1/2) := by
  refine ⟨kl,kr,?_,?_,?_,?_⟩
  · intro r
    linarith only [(f.inside (p r)).2.2.1,(axis_square (f.unit (p r)) (lo r).axis).2]
  · intro r
    have ax : (S (q r)).s=0 := by simpa only [upAt,neg_eq_zero] using (hi r).axis
    linarith only [(f.inside (q r)).2.2.2,(axis_square (f.unit (q r)) ax).2]
  · intro r
    linarith only [same_column f hz r (p r) (q r) (lo r) (hi r)]
  intro r near
  have h : Z-(S (q r)).y=1/2 := (hi r).touch near
  exact ⟨sub_eq_zero.mpr ((lo r).touch near),sub_eq_zero.mpr h⟩

end Domino.Equal
