import EqPerm
import EqFreeShape

/-! Every normalized optimal arrangement is a relabelling of a grid with one diamond. -/
noncomputable section
namespace Domino.Equal
open Independent101 Tn5

variable {ι : Type} [Fintype ι] {Z : ℝ} {m : ℕ} {f : ι → Tile}

theorem unit_shapes (n : Fintype.card ι = 2*m+1)
    (hz : 1+Real.sqrt 2 < Z) (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (p : Placed 1 (m+gap Z) Z f) :
    ∃ (k : ℕ) (a b : Fin m → ℝ) (e : Sum (Build.Wall m) Unit ≃ ι),
      Free.Allowed Z k a b ∧
      ∀ i, Wheel.square 1 (f (e i)) = Wheel.square 1 (Free.tiles Z k a b i) := by
  obtain ⟨S,F,A⟩ := as_family p
  obtain ⟨lo,hi,_⟩ := equal_counts F n hz zH (by unfold gap;linarith)
  obtain ⟨j,_,y,c,s,⟨k,kl,kr,x⟩,_⟩ := equal_center F n hz zH rfl
  choose l left using slots F hz zH rfl lo hi j y x
  choose u right using upper_slots F hz zH rfl lo hi j y x
  let a := fun r => (S (l r)).y-1/2
  let b := fun r => Z-(S (u r)).y-1/2
  have good : Free.Allowed Z k a b := allowed F hz kl kr l u left right
  let g := Free.tiles Z k a b
  let e : Sum (Build.Wall m) Unit → ι :=
    Sum.elim (fun t => if t.2 then u t.1 else l t.1) (fun _ => j)
  have same : ∀ i, Wheel.square 1 (f (e i)) = Wheel.square 1 (g i) := by
    rintro (⟨r,h⟩|⟨⟩)
    · cases h
      · change Wheel.square 1 (f (l r)) = Wheel.square 1 (Free.tiles Z k a b (.inl (r,false)))
        apply Free.same_brick (a:=a) (b:=b) (i:=(r,false)) (Z:=Z) (k:=k) (A (l r)) (F.unit _) (left r).axis (left r).col
        change (S (l r)).y = a r + 1/2
        unfold a
        ring
      change Wheel.square 1 (f (u r)) = Wheel.square 1 (Free.tiles Z k a b (.inl (r,true)))
      have axis : (S (u r)).s = 0 := by simpa only [upAt,neg_eq_zero] using (right r).axis
      apply Free.same_brick (a:=a) (b:=b) (i:=(r,true)) (Z:=Z) (k:=k) (A (u r)) (F.unit _) axis (right r).col
      change (S (u r)).y = Z-1-b r + 1/2
      unfold b
      ring
    exact Free.same_diamond (A j) (F.unit j) c s x y
  have placed := Free.placed good (by linarith [rtRange.1]) (by linarith [rtRange.2])
  have card : Fintype.card (Sum (Build.Wall m) Unit) = Fintype.card ι := by
    rw [n]
    simp [Build.Wall,Nat.mul_comm]
  exact ⟨k,a,b,Equiv.ofBijective e (index_bijective card placed e same),good,same⟩

end Domino.Equal
