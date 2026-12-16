import TriMinimum
import CountAll

noncomputable section
namespace S11.Tri
open Tn5 Domino Domino.Eleven Independent101 Trial.Bridge Trial.Count
variable {d : Data} {a : ℝ} {S : Fin 11 → Sq}

theorem represent (l : Resolved Fits) (u : Family d.L d.L S) :
    ∃ (p : Labels) (σ : Equiv.Perm (Fin 11)), S ∘ σ=applyTo d p := by
  obtain ⟨k,b,σ,e⟩ := fixed_pose l u
  obtain ⟨j,m⟩ := act_undo d.L k b
  refine ⟨(j,b),σ,?_⟩
  funext i
  have r := congrFun e i
  simp only [Function.comp_apply,act_eq] at r
  change S (σ i)=act d.L j b (d.pose i)
  rw [←r,m]

theorem no_duplicate (l : Resolved Fits) (u : Family d.L d.L S) :
    ∀ i, |(S i).s| < (S i).c := by
  obtain ⟨p,σ,e⟩ := represent l u
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  change |((S ∘ σ) j).s| < ((S ∘ σ) j).c
  rw [e]
  exact distinct d _ _ _

theorem all_of_one (l : Resolved Fits) (d : Data) :
    packings 1 d.L = Set.range (eight d) := by
  ext P
  constructor
  · rintro ⟨f,h,rfl⟩
    obtain ⟨S,u,q⟩ := Domino.Placed.represent h
    obtain ⟨p,σ,e⟩ := represent l u
    refine ⟨p,?_⟩
    unfold eight shapes unnumbered
    rw [←e]
    ext T
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,q _⟩
    rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact ⟨j,(q _).symm⟩
  rintro ⟨p,rfl⟩
  obtain ⟨f,h,q⟩ := Domino.Steps.place (feasible d p)
  refine ⟨f,h,?_⟩
  unfold unnumbered eight shapes
  exact congrArg Set.range (funext q)

theorem cardinal (l : Resolved Fits) (d : Data) (ha : 0<a) :
    (packings a (a*d.L)).ncard=8 := by
  rw [zoom_all ha,all_of_one l d,(zoom_inj ha).injOn.ncard_image,←Set.image_univ,
    (eight_unique d).injOn.ncard_image,Set.ncard_univ,Nat.card_eq_fintype_card]
  decide

end S11.Tri

namespace S11.Trial
open Tn5 Domino Domino.Eleven
open Count

def Eleven : Prop :=
  ∃! p : ℝ, Root p ∧ 3.8770835 ≤ side p ∧ side p ≤ 3.8770836 ∧
    ∀ a : ℝ, 0<a → (∀ L : ℝ, Domino.Fits 11 a L L ↔ a*side p ≤ L) ∧
      (packings a (a*side p)).ncard=8

end S11.Trial

namespace S11.Tri
open Tn5 Domino Domino.Eleven Trial.Count

theorem which (l : Resolved Fits) {d : Data} {a : ℝ} (ha : 0<a)
    (P : Layout) :
    P ∈ packings a (a*d.L) ↔ ∃! q : Labels, zoom ha (eight d q)=P := by
  rw [zoom_all ha,all_of_one l d,←Set.range_comp]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q,rfl,fun _ e => eight_unique d (zoom_inj ha e)⟩
  rintro ⟨q,e,_⟩
  exact ⟨q,e⟩

theorem eleven_count (l : Resolved Fits)
    {p a : ℝ} (r : Root p) (ha : 0<a) :
    (packings a (a*side p)).ncard=8 := by
  rw [←r.size]
  exact cardinal l r.data ha

theorem no_diagonal (l : Resolved Fits)
    {p : ℝ} (r : Root p) {S : Fin 11 → Sq} (f : Family (side p) (side p) S) :
    (∀ i, |(S i).s| < (S i).c) ∧
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)), D4 (side p) k b ∘ S ∘ σ = r.data.pose := by
  rw [←r.size] at f ⊢
  exact ⟨no_duplicate l f,fixed_pose l f⟩

theorem exact_eleven (l : Resolved Fits) : S11.Trial.Eleven := by
  obtain ⟨p,r⟩ := exists_root
  exact ⟨p,⟨r,r.band.1,r.band.2,fun _ e => ⟨fun _ => exact_if r l e,eleven_count l r e⟩⟩,
    fun _ h => unique h.1 r⟩

end S11.Tri
