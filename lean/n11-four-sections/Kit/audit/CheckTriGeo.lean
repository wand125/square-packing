import TriMain

namespace S11.Tri
open Tn5 Domino Domino.Eleven Domino.Eleven.Mark
open Independent101

example : StartSound Fits startBox := start_sound
example : TrimSound Fits trimBox := trim_sound

variable (h : Resolved Fits)
include h
example :
    ∃! p : ℝ,
      (0.3657693 < p ∧ p < 0.3657694 ∧
       5*p^8-10*p^7-2*p^6+14*p^5+12*p^4-6*p^3+2*p^2+2*p-1=0) ∧
      3.8770835 ≤ (4+6*p)/(1+2*p-p^2) ∧ (4+6*p)/(1+2*p-p^2) ≤ 3.8770836 ∧
      ∀ a : ℝ, 0<a →
        (∀ L : ℝ,
          (∃ f : Fin 11 → Independent101.Tile,
            (∀ i, Wheel.square a (f i) ⊆ {q | 0≤q.1 ∧ q.1≤L ∧ 0≤q.2 ∧ q.2≤L}) ∧
            (∀ i j, i≠j → Disjoint (interior (Wheel.square a (f i)))
              (interior (Wheel.square a (f j))))) ↔ a*((4+6*p)/(1+2*p-p^2)) ≤ L) ∧
        ({P : Set (Set (ℝ × ℝ)) | ∃ f : Fin 11 → Independent101.Tile,
          Domino.Placed a (a*((4+6*p)/(1+2*p-p^2))) (a*((4+6*p)/(1+2*p-p^2))) f ∧
          Set.range (fun i => Wheel.square a (f i))=P}).ncard=8 := exact_eleven h

example (d : Data) (S : Fin 11 → Sq) (f : Family d.L d.L S) :
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)),
      Near d (D4 d.L k b ∘ S ∘ σ) :=
  near_pose h f

example (p : ℝ) (r : Root p) (S : Fin 11 → Sq) (f : Family (side p) (side p) S) :
    (∀ i, |(S i).s| < (S i).c) ∧
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)), D4 (side p) k b ∘ S ∘ σ = r.data.pose :=
  no_diagonal h r f

example (d : Data) (a : ℝ) (ha : 0 < a) (P : Trial.Count.Layout) :
    P ∈ Trial.Count.packings a (a*d.L) ↔
    ∃! q : Trial.Count.Labels, Trial.Count.zoom ha (Trial.Count.eight d q)=P :=
  which h ha P

example (p a : ℝ) (r : Root p) (ha : 0 < a) :
    (Trial.Count.packings a (a*side p)).ncard=8 :=
  eleven_count h r ha

#print axioms S11.Tri.start_sound
#print axioms S11.Tri.trim_sound
#print axioms S11.Tri.initial
#print axioms S11.Tri.near_pose
#print axioms S11.Tri.exact_eleven
#print axioms S11.Tri.no_diagonal
#print axioms S11.Tri.which
#print axioms S11.Tri.eleven_count
end S11.Tri
