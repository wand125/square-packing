import DomFinal

/-! Summing the two sections directly bounds every even packing. -/
noncomputable section
namespace Domino
open Tn5 Finset
variable {m n : ℕ} {a W Z : ℝ}

def ceiling : ℝ := 4-Real.sqrt 2

theorem ceiling_lo : 1+Real.sqrt 2 ≤ ceiling := by
  unfold ceiling
  linarith only [rtRange.2]

private theorem section_total (A : Sq) (u : A.Unit) :
    1 ≤ asPay A ceiling A.y + asPay A ceiling (ceiling-A.y) := by
  apply le_trans _ (both_le twin_bound u ceiling_lo le_rfl A.y)
  unfold ceiling
  split_ifs <;> linarith [rtRange.1,rtRange.2]

theorem count_bound (n0 : 0 < n) (hZ : Z ≤ ceiling) (g : Fits n 1 W Z) :
    (n:ℝ) ≤ 2*W := by
  obtain ⟨S,f⟩ := unit_model (g.larger le_rfl hZ)
  let k : Fin n := ⟨0,n0⟩
  have w0 : 0 ≤ W := by
    linarith only [(f.unit k).h_lo,(f.inside k).1,(f.inside k).2.1]
  have lo := f.capacity w0 (Y:=D) le_rfl (fun i => (S i).y)
    (fun i => (f.inside i).2.2.1) (fun _ => rfl)
  have hi := f.capacity w0 (Y:=ceiling-D) le_rfl (fun i => ceiling-(S i).y)
    (fun i => by linarith [(f.inside i).2.2.2])
    (fun i => by rw [show ceiling-D-(S i).y = -(D-(ceiling-(S i).y)) by ring,abs_neg])
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => section_total (S i) (f.unit i))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at bound
  linarith only [bound,lo,hi]

theorem even_lower (hm : 1 ≤ m) (hi : Z ≤ ceiling) (g : Fits (2*m) 1 W Z) :
    (m:ℝ) ≤ W := by
  have h := count_bound (by omega) hi g
  push_cast at h
  linarith only [h]

theorem short_odd_lower (hi : Z ≤ 1+Real.sqrt 2) (g : Fits (2*m+1) 1 W Z) :
    (m:ℝ)+1 ≤ W := by
  have q := unit_width le_rfl ceiling_lo row_wide twin_bound (g.larger le_rfl hi)
  linarith only [q]

end Domino
