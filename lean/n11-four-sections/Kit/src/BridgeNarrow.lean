import BridgeTrial

noncomputable section
namespace S11.Trial.Bridge
open Tn5 Domino Domino.Eleven

def foldBack (A : Sq) : Sq := ⟨Mark.cap-A.x,Mark.cap-A.y,A.c,A.s⟩

structure Table (t : Init.Window) (A : Sq) : Prop where
  xl : t.rect.l+1 ≤ 1000000*A.x
  xr : 1000000*A.x+1 ≤ t.rect.r
  yb : t.rect.b+1 ≤ 1000000*A.y
  yu : 1000000*A.y+1 ≤ t.rect.u
  sl : t.lo*A.c ≤ 1000*(A.c+A.s)
  sh : 1000*(A.c+A.s) ≤ t.hi*A.c

variable {W : ℝ} {A : Sq} {t : Init.Window}

theorem slope_map (u : A.Unit) (v : Init.Tilt t false (item A)) :
    t.lo*A.c ≤ 1000*(A.c+A.s) ∧ 1000*(A.c+A.s) ≤ t.hi*A.c := by
  rcases ori u with ⟨g,h⟩|⟨g,h⟩ <;>
    rcases v with v|v <;> rw [g,h] at v
  · exact v.2
  · exact (not_lt_of_ge (le_trans (le_abs_self _) u.2) v.1).elim
  · exact (not_lt_of_ge (le_trans (neg_le_abs _) u.2) v.1).elim
  have e : t.lo*A.c ≤ 1000*(A.c+ -(-A.s)) ∧ 1000*(A.c+ -(-A.s)) ≤ t.hi*A.c := v.2
  rwa [neg_neg] at e

theorem tabulate (u : A.Unit) (loc : Init.Loc t (item A))
    (tilt : Init.Tilt t false (item A)) : Table t (foldBack A) := by
  obtain ⟨g,h⟩ := slope_map u tilt
  refine ⟨?_,?_,?_,?_,g,h⟩
  all_goals
    simp only [Init.Loc,item,Init.cap,Nat.cast_ofNat,foldBack,Mark.cap] at loc ⊢
    linarith

theorem combine (k : Fin 4) (b : Bool) :
    ∃ (h : Fin 4) (d : Bool), ∀ A : Sq,
      foldBack (Mark.orientBy k b A)=Mark.orientBy h d A := by
  refine ⟨![(2:Fin 4),3,0,1] k,b,?_⟩
  intro A
  fin_cases k <;> cases b <;>
    simp [foldBack,Mark.orientBy,Mark.orbit,Mark.spin,Mark.sw]

structure Narrow (t : Init.Window) (A : Sq) : Prop where
  xl : t.rect.l+0.5 ≤ 1000000*A.x
  xr : 1000000*A.x+0.5 ≤ t.rect.r
  yb : t.rect.b+0.5 ≤ 1000000*A.y
  yu : 1000000*A.y+0.5 ≤ t.rect.u
  sl : t.lo*A.c ≤ 1000*(A.c+A.s)
  sh : 1000*(A.c+A.s) ≤ t.hi*A.c

theorem shift (p : 3.8770835 ≤ W) (q : W ≤ Mark.cap) (h : Table t A) :
    Narrow t (offset Mark.cap W A) := by
  unfold Mark.cap at *
  refine ⟨?_,?_,?_,?_,h.sl,h.sh⟩
  all_goals
    simp only [offset]
    linarith only [p,q,h.xl,h.xr,h.yb,h.yu]

theorem relax {l r u v i j : ℝ} (h : Narrow t A)
    (p : 1000000*l ≤ t.rect.l+0.5) (q : (t.rect.r:ℝ) ≤ 1000000*r+0.5)
    (s : 1000000*u ≤ t.rect.b+0.5) (w : (t.rect.u:ℝ) ≤ 1000000*v+0.5)
    (k : (t.lo:ℝ)=1000*(1+i)) (z : (t.hi:ℝ)=1000*(1+j)) :
    Band A l r u v i j := by
  have a := h.sl
  have b := h.sh
  rw [k] at a
  rw [z] at b
  exact ⟨by linarith only [h.xl,p],by linarith only [h.xr,q],by linarith only [h.yb,s],
    by linarith only [h.yu,w],by linarith only [a],by linarith only [b]⟩

set_option maxHeartbeats 800000 in
theorem near {d : Data} {S : Fin 11 → Sq} (h : Family d.L d.L S)
    (t : ∀ i : Fin 11, Narrow (Init.target i.val) (S i)) : Near d S := by
  have a0 : d.pose 0 = Data.upright (1/2) (d.L-1/2) := rfl
  have a1 : d.pose 1 = Data.upright (1/2) (1/2) := rfl
  have a3 : d.pose 3 = Data.upright (d.L-3/2) (d.L-1/2) := rfl
  have a4 : d.pose 4 = Data.upright (d.L-1/2) (d.L-1/2) := rfl
  refine ⟨h,relax (t 0) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 1) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 2) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 3) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 4) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 5) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 6) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 7) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 8) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 9) ?_ ?_ ?_ ?_ ?_ ?_,
    relax (t 10) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [a0,a1,a3,a4,Data.upright,Init.target]
  all_goals linarith only [d.rL.1,d.rL.2]

end S11.Trial.Bridge
