import TriMain
import TriResolved

namespace S11.Single
open Tn5 Domino Domino.Eleven Domino.Eleven.Mark

theorem completed : S11.Trial.Eleven := Tri.exact_eleven Tri.resolved

theorem exact_pose {p : ℝ} (r : Root p)
    {S : Fin 11 → Sq} (f : Family (side p) (side p) S) :
    (∀ i, |(S i).s| < (S i).c) ∧
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)),
      D4 (side p) k b ∘ S ∘ σ = r.data.pose :=
  Tri.no_diagonal Tri.resolved r f

theorem describe {d : Data} {a : ℝ} (ha : 0<a) (P : Trial.Count.Layout) :
    P ∈ Trial.Count.packings a (a*d.L) ↔
      ∃! q : Trial.Count.Labels, Trial.Count.zoom ha (Trial.Count.eight d q)=P :=
  Tri.which Tri.resolved ha P

theorem reduce_one (d : Data) {S : Fin 11 → Sq} (f : Family d.L d.L S) :
    ∃ (k : Fin 4) (b : Bool) (σ : Equiv.Perm (Fin 11)),
      Near d (D4 d.L k b ∘ S ∘ σ) :=
  Tri.near_pose Tri.resolved f

theorem count_eight {p a : ℝ} (r : Root p) (ha : 0 < a) :
    (Trial.Count.packings a (a*side p)).ncard=8 :=
  Tri.eleven_count Tri.resolved r ha

end S11.Single
