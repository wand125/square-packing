import SingleSolo
import BridgeSymm

noncomputable section
namespace S11.Single
open Tn5 Domino Domino.Eleven Domino.Eleven.Mark
variable {a : Sq} {p : Pt} {z : Label} {S : Fin 11 → Sq} {f : Fin 11 → Label}

/-- The priority depends only on mark class, hence commutes with every
    symmetry. The side class has precedence over the corner class. -/
def weight (z : Label) : Nat := if z.1=1 then 2 else if z.1=0 then 1 else 0

def Left (z : Label) := z=(0,0) ∨ z=(0,3) ∨ z=(1,3) ∨ z=(2,0) ∨ z=(2,3)
instance (z : Label) : Decidable (Left z) := by unfold Left; infer_instance

abbrev Present (z q m u : Label) : Prop := u=m ∨ u=z ∧ m=q

/-- z is the sole unused mark. If a square also contains z, q is its label.
    Otherwise q=z. No restriction on diagonally opposite inner marks. -/
structure Tagged (S : Fin 11 → Sq) (f : Fin 11 → Label) (z q : Label) : Prop where
  range : ∀ l, (∃ i, f i=l) ↔ l≠z
  hits : ∀ i u, holds (S i) u ↔ Present z q (f i) u
  preferred : weight z ≤ weight q

theorem select (g : Family cap cap S) : ∃ f z q, Tagged S f z q := by
  classical
  have pick (j : Fin 11) : ∃ z, holds (S j) z ∧ ∀ u, holds (S j) u → weight u ≤ weight z := by
    let marks := Finset.univ.filter (holds (S j))
    obtain ⟨l,h⟩ := chooseHit (in_box g j)
    have poss : marks.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ l,h⟩⟩
    obtain ⟨m,a,b⟩ := Finset.exists_max_image marks weight poss
    exact ⟨m,(Finset.mem_filter.mp a).2,fun u y => b u (Finset.mem_filter.mpr ⟨Finset.mem_univ u,y⟩)⟩
  choose f b p using pick
  have inj : Function.Injective f := by
    intro i j e
    exact unique_hit g (b i) (e.symm ▸ b j)
  have size : (Finset.univ.image f).card = 11 := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
    rfl
  have k : (Finset.univ \ Finset.univ.image f).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),size,Finset.card_univ]
    rfl
  obtain ⟨z,h⟩ := Finset.card_eq_one.mp k
  have range (l : Label) : (∃ i, f i=l) ↔ l≠z := by
    have m : l ∈ (Finset.univ \ Finset.univ.image f) ↔ l=z := by rw [h];simp
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_image] at m
    exact (not_iff_not.mp (by simpa using m))

  have other : ∃ q, weight z ≤ weight q ∧ ∀ i, holds (S i) z ↔ f i=q := by
    by_cases w : ∃ i, holds (S i) z
    · obtain ⟨j,d⟩ := w
      exact ⟨f j,p j z d,fun i => ⟨fun u => congrArg f (unique_hit g u d),
        fun e => (inj e).symm ▸ d⟩⟩
    exact ⟨z,le_rfl,fun i => ⟨fun u => (w ⟨i,u⟩).elim,fun e => e ▸ b i⟩⟩
  obtain ⟨q,e,v⟩ := other
  refine ⟨f,z,q,range,?_,e⟩
  intro i u
  constructor
  · intro d
    by_cases a : u=z
    · subst u
      exact .inr ⟨rfl,(v i).mp d⟩
    obtain ⟨j,r⟩ := (range u).mpr a
    have t := unique_hit g d (r ▸ b j : holds (S j) u)
    exact .inl (t.symm ▸ r.symm)
  rintro (rfl|⟨rfl,r⟩)
  · exact b i
  exact (v i).mpr r

/-- For an adjacent inner pair put both marks on the left. A possible
    opposite pair has no effect on the allowed forbidden lists. -/
def Allowed (z q : Label) :=
  Left z ∧ (z=(2,0) → q≠(2,1)) ∧ (z=(2,3) → q≠(2,2))
instance (z q : Label) : Decidable (Allowed z q) := by unfold Allowed; infer_instance

def rotate (k : Fin 4) (z : Label) : Label := (z.1,z.2+k)
def mirror (z : Label) := tr (ro z)
def reflected (a : Sq) := sw (spin a)

theorem rotates (k : Fin 4) (z : Label) : holds (orbit k a) (rotate k z) ↔ holds a z := by
  fin_cases k
  · erw [(by decide : ∀ u, rotate 0 u=u) z]
    rfl
  · erw [(by decide : ∀ u, rotate 1 u=ro u) z]
    exact spin_iff
  · erw [(by decide : ∀ u, rotate 2 u=ro (ro u)) z]
    exact spin_iff.trans spin_iff
  erw [(by decide : ∀ u, rotate 3 u=ro (ro (ro u))) z]
  exact spin_iff.trans (spin_iff.trans spin_iff)

theorem bijective (k : Fin 4) : Function.Bijective (rotate k) := by
  have e : Function.LeftInverse (rotate (-k)) (rotate k) := by intro u; revert u k; decide
  have r : Function.RightInverse (rotate (-k)) (rotate k) := by intro u; revert u k; decide
  exact ⟨e.injective,r.surjective⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
theorem target (z q : Label) : ∃ k : Fin 4, Allowed (rotate k z) (rotate k q) := by
  revert q z
  decide

variable {q : Label}

theorem Tagged.map (h : Tagged S f z q) {F : Label → Label} {G : Sq → Sq}
    (b : Function.Bijective F) (m : ∀ l, (F l).1=l.1)
    (w : ∀ a l, holds (G a) (F l) ↔ holds a l) :
    Tagged (G ∘ S) (F ∘ f) (F z) (F q) := by
  refine ⟨?_,?_,?_⟩
  · intro l
    obtain ⟨r,rfl⟩ := b.2 l
    simpa only [Function.comp_apply,b.1.eq_iff,ne_eq] using h.range r
  · intro i u
    obtain ⟨r,rfl⟩ := b.2 u
    simpa only [Function.comp_apply,Present,b.1.eq_iff] using (w (S i) r).trans (h.hits i r)
  simpa only [weight,m] using h.preferred

structure Aligned (S : Fin 11 → Sq) (f : Fin 11 → Label) (z q : Label) : Prop extends
    Tagged S f z q where
  ok : Allowed z q

theorem rotate_start (g : Family cap cap S) :
    ∃ k : Fin 4, ∃ f z q, Aligned (orbit k ∘ S) f z q := by
  obtain ⟨f,z,q,t⟩ := select g
  obtain ⟨k,l⟩ := target z q
  have w := fun a l => rotates (a:=a) k l
  exact ⟨k,rotate k ∘ f,rotate k z,rotate k q,t.map (bijective k) (fun _ => rfl) w,l⟩

theorem mirror_iff : holds (reflected a) (mirror z) ↔ holds a z :=
  sw_iff.trans spin_iff

theorem mirror_bij : Function.Bijective mirror := tr_bij.comp ro_bij

theorem Aligned.flip (t : Aligned S f z q) :
    Aligned (reflected ∘ S) (mirror ∘ f) (mirror z) (mirror q) :=
  ⟨t.toTagged.map mirror_bij (fun _ => rfl) (fun _ _ => mirror_iff),
    (by decide : ∀ u v, Allowed u v → Allowed (mirror u) (mirror v)) z q t.ok⟩

def Low (S : Fin 11 → Sq) (f : Fin 11 → Label) : Prop :=
  ∀ i, f i=(1,3) → (S i).y ≤ diag

theorem mirror_low (g : Family cap cap S) (t : Tagged S f z q) (n : ¬Low S f) :
    Low (reflected ∘ S) (mirror ∘ f) := by
  intro i e
  unfold Low at n
  push Not at n
  obtain ⟨j,k,l⟩ := n
  have b : f i=(1,3) := mirror_bij.1 (e.trans (by decide : (1,3) = mirror (1,3)))
  have p := (t.hits i (f i)).mpr (.inl rfl)
  rw [b,← k] at p
  have r := unique_hit g p ((t.hits j (f j)).mpr (.inl rfl))
  subst j
  change cap-(S i).y ≤ diag
  unfold cap diag at *
  linarith

theorem flip_orbit (k : Fin 4) (a : Sq) :
    orientBy (k+1) true a=reflected (orbit k a) := by
  change sw (orbit (k+1) a) = sw (spin (orbit k a))
  fin_cases k
  · rfl
  · rfl
  · rfl
  change sw a = sw (spin (spin (spin (spin a))))
  simp [spin]

theorem families (g : Family cap cap S) (k : Fin 4) (b : Bool) :
    Family cap cap (orientBy k b ∘ S) := by
  have e : orientBy k b=Trial.Bridge.act cap k b := by
    funext a
    fin_cases k <;> cases b <;> rfl
  rw [e]
  exact Trial.Bridge.fam_act g k b

theorem normalize (g : Family cap cap S) :
    ∃ k b f z q, Aligned (orientBy k b ∘ S) f z q ∧ Low (orientBy k b ∘ S) f := by
  obtain ⟨k,f,z,q,t⟩ := rotate_start g
  by_cases h : Low (orbit k ∘ S) f
  · exact ⟨k,false,f,z,q,t,h⟩
  have u : Family cap cap (orbit k ∘ S) := families g k false
  refine ⟨k+1,true,mirror ∘ f,mirror z,mirror q,?_⟩
  rw [show orientBy (k+1) true = reflected ∘ orbit k from funext (flip_orbit k)]
  exact ⟨t.flip, mirror_low u t.toTagged h⟩

end S11.Single
