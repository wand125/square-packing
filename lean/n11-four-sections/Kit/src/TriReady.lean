import TriLabels

noncomputable section
namespace S11.Tri.Local
open Tn5 Domino Domino.Eleven Domino.Eleven.Mark
open Trial
open Single (Aligned Low holds Present)
variable {z q : Label} {S : Fin 11 → Sq} {f : Fin 11 → Label} {v : Nat → Fin 11}

def Distinct (v : Nat → Fin 11) : Prop :=
  ∀ i j, active 2 i → active 2 j → v i=v j → i=j

private theorem outside_of {a : Sq} {m : Box} (u : a.Unit)
    (k : ¬hit a ((m.l:ℝ)/1000000,(m.b:ℝ)/1000000)) : outside m (Bridge.item a) := by
  have fee (p : ℝ) : Arc.fee p p = 1 := by
    rw [Arc.fee,show Arc.dot p p=1 by unfold Arc.dot Arc.lin; linarith only [Arc.sq p],
      show Arc.det p p=0 by unfold Arc.det Arc.lin; ring,abs_one,abs_zero,add_zero]
  rw [outside,Arc.axes,fee]
  by_contra! v
  apply k
  change |(Bridge.item a).c*(2*(1000000*a.x-m.l))+(Bridge.item a).s*(2*(1000000*a.y-m.b))| < _ ∧
    |(Bridge.item a).c*(2*(1000000*a.y-m.b))+(Bridge.item a).s*(-(2*(1000000*a.x-m.l)))| < _ at v
  simp only [hit,Sq.Inn,abs_lt]
  rcases Bridge.ori u with ⟨g,d⟩|⟨g,d⟩ <;> rw [g,d,abs_lt,abs_lt] at v <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [v.1.1,v.1.2,v.2.1,v.2.2]

theorem placed (g : Family cap cap S) (t : Aligned S f z q) (y : Low S f)
    {i : Nat} (h : active 2 i) (e : f (v i)=slot (row z) i) :
    Fits i (tag (chosen z q) i) (Bridge.item (S (v i))) := by
  obtain ⟨p,r,u,s⟩ := g.inside (v i)
  have a := (g.unit (v i)).h_lo
  obtain ⟨_,_,l,⟨dk,yes⟩,outs⟩ := info t.ok t.preferred h
  have w (r : Label) : holds (S (v i)) r ↔ Present z q (slot (row z) i) r := by rw [t.hits,e]
  refine ⟨?_,?_,?_,?_,Bridge.packed g _,?_,?_,?_⟩
  · change 0 ≤ 1000000*(S (v i)).x
    linarith
  · simp only [Bridge.item,Init.cap,Nat.cast_ofNat]
    unfold cap at r
    linarith
  · change 0 ≤ 1000000*(S (v i)).y
    linarith
  · simp only [Bridge.item,Init.cap,Nat.cast_ofNat]
    unfold cap at s
    linarith
  · intro k
    have w7 := y (v i) (e.trans (l k))
    unfold diag at w7
    simp only [Bridge.item,Init.half,Nat.cast_ofNat]
    linarith

  · rw [←dk]
    exact centre (g.unit _) ((w _).mpr yes)
  intro j p
  obtain ⟨e1,no⟩ := outs j p
  apply outside_of (g.unit _)
  intro hitj
  apply no
  apply (w _).mp
  rw [holds,coordinates,e1]
  exact hitj

theorem assign (g : Family cap cap S) (t : Aligned S f z q) (y : Low S f) :
    ∃ (v : Nat → Fin 11) (r : Fin 5), Admitted Fits (Bridge.trial S v) (tag r) ∧ Distinct v := by
  classical
  have a (i : Nat) : ∃ j, active 2 i → f j=slot (row z) i := by
    by_cases h : active 2 i
    · obtain ⟨j,q⟩ := (t.range _).mpr (info t.ok t.preferred h).1
      exact ⟨j,fun _ => q⟩
    exact ⟨0,fun v => (h v).elim⟩
  choose v p using a
  have inj : Distinct v := by
    intro i j l r e
    have w : slot (row z) i=slot (row z) j := (p i l).symm.trans ((congrArg f e).trans (p j r))
    exact (linked (row z) l r).2 w
  refine ⟨v,chosen z q,⟨?_,?_⟩,inj⟩
  · intro i h
    exact ⟨(info t.ok t.preferred h).2.1,placed g t y h (p i h),Bridge.prange (g.unit _)⟩
  intro i j l r d
  exact ⟨(linked (chosen z q) l r).1,Bridge.pair_of (g.unit _) (g.unit _) (g.sep _ _ (fun e => d (inj i j l r e)))⟩

end S11.Tri.Local
