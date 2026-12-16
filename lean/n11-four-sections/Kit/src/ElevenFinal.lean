import ElevenFamily
import ElevenSymm
import ElevenCore
import ElevenCorner

noncomputable section
namespace Domino.Eleven
open Tn5

theorem Root.size {p : ℝ} (h : Root p) : h.data.L = side p := by
  unfold Root.data
  cases h.tight
  rfl

theorem Root.band {p : ℝ} (h : Root p) : 3.8770835 ≤ side p ∧ side p ≤ 3.8770836 := by
  rw [← h.size]
  exact h.data.rL

theorem upper {p : ℝ} (h : Root p) : Fits 11 1 (side p) (side p) := by
  rw [← h.size]
  exact Steps.family_fits h.data.family

def offset (l L : ℝ) (A : Sq) : Sq := ⟨A.x+(L-l)/2,A.y+(L-l)/2,A.c,A.s⟩

variable {l L : ℝ} {S : Fin 11 → Sq}

theorem enlarge (h : Family l l S) (e : l ≤ L) :
    Family L L (offset l L ∘ S) := by
  refine ⟨h.unit,?_,?_⟩
  · intro i
    obtain ⟨x1,x2,y1,y2⟩ := h.inside i
    simp only [Function.comp_apply,offset,Sq.h] at *
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · intro i j q
    obtain ⟨u,v,x,y⟩ := h.sep i j q
    refine ⟨u,v,x,?_⟩
    simpa only [Along,Function.comp_apply,offset,Sq.w,add_sub_add_right_eq_sub] using y

def D4 (L : ℝ) (k : Fin 4) (b : Bool) (A : Sq) : Sq :=
  offset Mark.cap L (Mark.orientBy k b (offset L Mark.cap A))

theorem local_unique {d : Data} {S : Fin 11 → Sq} (h : Near d S) : S = d.pose :=
  restore h (core h (six h))

end Domino.Eleven
