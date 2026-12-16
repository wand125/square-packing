import TriGeo
import BridgeTrial
import SingleSolo

noncomputable section
namespace S11.Tri.Local
open Tn5 Domino Domino.Eleven Domino.Eleven.Mark
open Trial Trial.Bridge
open Single (holds dot)
variable {a : Sq} {z : Label}

theorem corner_point (u : a.Unit) (x y : Nat) (p : hit a ((x:ℝ)/1000000,(y:ℝ)/1000000)) :
    CoverPoint (item a) x y := by
  simp only [hit,Sq.Inn,abs_lt] at p
  change |(item a).c*((x:ℝ)-1000000*a.x)+(item a).s*((y:ℝ)-1000000*a.y)| ≤ 500000 ∧
    |(item a).c*((y:ℝ)-1000000*a.y)+(item a).s*(1000000*a.x-(x:ℝ))| ≤ 500000
  rcases ori u with ⟨g,d⟩|⟨g,d⟩ <;> rw [g,d,abs_le,abs_le] <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
theorem coordinates (l : Label) :
    dot l = (((dotBox (key l)).l:ℝ)/1000000,((dotBox (key l)).b:ℝ)/1000000) := by
  rcases l with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [dot,Mark.turn,rot,Single.I,Single.W,C,low,diag,cap,key,dotBox,pt,
      Init.half]

theorem centre (u : a.Unit) (h : holds a z) : Own (dotBox (key z)) (item a) := by
  let m := dotBox (key z)
  have f : m.l=m.r ∧ m.b=m.u := (by decide : ∀ l : Label,
    (dotBox (key l)).l=(dotBox (key l)).r ∧ (dotBox (key l)).b=(dotBox (key l)).u) z
  rw [holds,coordinates] at h
  have r := corner_point u m.l m.b h
  change Init.Assigned m (item a) ∧ Init.Nearby m (item a)
  unfold Init.Assigned Init.Nearby
  rw [←f.1,←f.2]
  refine ⟨⟨(le_abs_self _).trans r.1,(le_abs_self _).trans r.2,?_,?_⟩,point_range r⟩
  · have v := (neg_le_abs _).trans r.1
    unfold Arc.lin at v ⊢
    linarith only [v]
  have v := (neg_le_abs _).trans r.2
  unfold Arc.lin at v ⊢
  linarith only [v]

end S11.Tri.Local
