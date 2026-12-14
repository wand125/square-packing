import EqShape
import EqCoordinates

/-! The equality cases, up to permutation of the pieces.
    The endpoint Z = 1 + √2 is intentionally excluded. -/
noncomputable section
namespace Domino.Equal
open Independent101

theorem classification_iff {ι : Type} [Fintype ι] {m : ℕ} {Z s : ℝ}
    (n : Fintype.card ι = 2*m+1) (hs : 0 < s)
    (hz : 1+Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1) (f : ι → Tile) :
    Placed s (s*(m+gap Z)) (s*Z) f ↔
      ∃ (k : ℕ) (a b : Fin m → ℝ) (e : Sum (Build.Wall m) Unit ≃ ι),
        Free.Allowed Z k a b ∧
        ∀ i, Wheel.square s (f (e i)) = Wheel.square s (Wheel.dilate s (Free.tiles Z k a b i)) := by
  constructor
  · intro p
    have h := actual_dilate p (inv_pos.mpr hs)
    rw [inv_mul_cancel₀ hs.ne',←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul,
      ←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul] at h
    obtain ⟨k,a,b,e,q,same⟩ := unit_shapes n hz zH h
    exact ⟨k,a,b,e,q,fun i => scaled_eq hs _ _ (same i)⟩
  rintro ⟨k,a,b,e,q,same⟩
  have u := Free.placed q (by linarith [rtRange.1]) (by linarith [rtRange.2])
  have p := actual_dilate u hs
  rw [mul_one] at p
  exact transfer p e same

theorem nine_iff {s : ℝ} (hs : 0 < s) (f : Fin 9 → Tile) :
    Placed s (2*(s*H)) (s*H) f ↔
      ∃ (k : ℕ) (a b : Fin 4 → ℝ) (e : Sum (Build.Wall 4) Unit ≃ Fin 9),
        (k=1 ∨ k=2 ∨ k=3) ∧
        (∀ r, 0 ≤ a r ∧ 0 ≤ b r ∧ a r+b r ≤ Real.sqrt 2/3) ∧
        (∀ r : Fin 4, r.val+1=k ∨ r.val=k → a r=0 ∧ b r=0) ∧
        ∀ i, Wheel.square s (f (e i)) =
          Wheel.square s (Wheel.dilate s (Free.tiles H k a b i)) := by
  have hz : 1+Real.sqrt 2 < H := by unfold H;linarith [rtRange.2]
  have zH : H ≤ 5*Real.sqrt 2/2-1 := by unfold H;linarith [rtRange.1]
  have e := classification_iff (m:=4) (Fintype.card_fin _) hs hz zH f
  rw [show 2*(s*H)=s*((4:ℕ)+gap H) by norm_num [gap,H];ring,e]
  constructor
  · rintro ⟨k,a,b,idx,h,r⟩
    have kl := h.left
    have kr := h.right
    refine ⟨k,a,b,idx,by omega,fun i => ⟨h.low i,h.high i,?_⟩,h.near,r⟩
    have pair := h.pair i
    unfold H at pair
    linarith
  rintro ⟨k,a,b,idx,ks,pair,near,r⟩
  refine ⟨k,a,b,idx,⟨by omega,by omega,fun i => (pair i).1,
    fun i => (pair i).2.1,?_,near⟩,r⟩
  intro i
  unfold H
  linarith only [(pair i).2.2]

#print axioms classification_iff
#print axioms nine_iff

end Domino.Equal
