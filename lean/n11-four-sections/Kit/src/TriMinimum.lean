import TriReady
import BridgeNarrow

noncomputable section
namespace S11.Tri
open Tn5 Domino Domino.Eleven Domino.Eleven.Mark
variable {a : Sq} {p : Pt} {z : Label} {S : Fin 11 → Sq} {f : Fin 11 → Label}

open Trial
open Trial.Bridge (trial Table pre pre_ok combine perm_family tabulate
   family_d4 Narrow shift near)

open Local (Distinct tag)
open Single (families)

/-- One and the same calculation applies to every packing in the outer square. -/
theorem initial (h : Family cap cap S) :
    ∃ (k : Fin 4) (b : Bool) (v : Nat → Fin 11) (r : Fin 5),
      Admitted Fits (trial (orientBy k b ∘ S) v) (tag r) ∧ Distinct v := by
  obtain ⟨k,b,f,z,q,t,w⟩ := Single.normalize h
  exact ⟨k,b,Local.assign (families h k b) t w⟩

theorem order {v : Nat → Fin 11} (r : Distinct v) :
    ∃ σ : Equiv.Perm (Fin 11), ∀ j, σ j=v (pre j) := by
  have g : Function.Injective (v ∘ pre) := by
    intro i j e
    obtain ⟨m,u⟩ := pre_ok i
    obtain ⟨n,w⟩ := pre_ok j
    have eq := r _ _ m n e
    rw [eq] at u
    exact Fin.ext (u.symm.trans w)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp g),fun _ => rfl⟩

theorem table (l : Resolved Fits) (h : Family cap cap S) :
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)),
      Family cap cap (orientBy k b ∘ S ∘ σ) ∧
      ∀ j : Fin 11, Table (Init.target j.val) (orientBy k b (S (σ j))) := by
  obtain ⟨k,b,v,row,t,r⟩ := initial h
  obtain ⟨σ,u⟩ := order r
  obtain ⟨m,y,w⟩ := combine k b
  refine ⟨m,y,σ,families (perm_family h σ) m y,?_⟩
  intro j
  obtain ⟨p,q⟩ := pre_ok j
  have g := l _ (tag row) t _ p
  simp only [Init.Goal,trial,Function.comp_apply,q] at g
  rw [←w,u]
  exact tabulate ((families h k b).unit _) g.1 g.2

theorem return_table (l : Resolved Fits) {L : ℝ} (p : 3.8770835 ≤ L) (q : L ≤ cap)
    (h : Family L L S) :
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)),
      Family L L (D4 L k b ∘ S ∘ σ) ∧
      ∀ i : Fin 11, Narrow (Init.target i.val) ((D4 L k b ∘ S ∘ σ) i) := by
  obtain ⟨k,b,σ,_,t⟩ := table l (enlarge h q)
  exact ⟨k,b,σ,family_d4 (perm_family h σ) k b,fun i => shift p q (t i)⟩

theorem near_pose (l : Resolved Fits) {d : Data} (h : Family d.L d.L S) :
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)), Near d (D4 d.L k b ∘ S ∘ σ) := by
  have q : d.L ≤ cap := by unfold cap; linarith only [d.rL.2]
  obtain ⟨k,b,σ,p,t⟩ := return_table l d.rL.1 q h
  exact ⟨k,b,σ,near p t⟩

theorem fixed_pose (l : Resolved Fits) {d : Data} (h : Family d.L d.L S) :
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)), D4 d.L k b ∘ S ∘ σ = d.pose := by
  obtain ⟨k,b,σ,t⟩ := near_pose l h
  exact ⟨k,b,σ,local_unique t⟩

theorem lower_if {d : Data} (proof : Resolved Fits) {l : ℝ} (h : Domino.Fits 11 1 l l) :
    d.L ≤ l := by
  by_contra! lt
  obtain ⟨S,f⟩ := unit_model h

  obtain ⟨k,b,σ,e⟩ := fixed_pose proof (enlarge f lt.le)
  -- The same centred embedding into cap is obtained directly or via d.L.
  -- Hence a tile in the smaller box cannot reach the left wall at d.L.
  have shifted (A : Sq) : offset d.L cap (offset l d.L A) = offset l cap A := by
    simp [offset]
    constructor <;> ring
  have z := congrArg Sq.x (congrFun e 1)
  change (D4 d.L k b (offset l d.L (S (σ 1)))).x=1/2 at z
  rw [D4,shifted] at z
  have g := family_d4 f k b
  have w := (g.unit (σ 1)).h_lo.trans (g.inside (σ 1)).1
  simp only [Function.comp_apply,D4,offset] at w z
  linarith only [w,z,lt]

theorem exact_if {p : ℝ} (r : Root p) (proof : Resolved Fits)
    {a L : ℝ} (ha : 0 < a) :
    Domino.Fits 11 a L L ↔ a*side p ≤ L := by
  rw [Domino.normalize ha,mul_comm a,← le_div_iff₀ ha]
  constructor
  · intro h
    rw [← r.size]
    exact lower_if (d:=r.data) proof h
  intro e
  exact (upper r).larger e e


end S11.Tri
