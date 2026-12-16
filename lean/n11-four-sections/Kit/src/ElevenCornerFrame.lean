import ElevenCornerPoint

noncomputable section
namespace Domino.Eleven.Corner
open Tn5

variable {a b : Sq} {d : Data} {S : Fin 11 → Sq}

theorem range_A (h : Near d S) :
    Band (S 0) (1/2-0.05) (1/2+0.05) (d.L-1/2-0.05) (d.L-1/2+0.05) (-0.05) 0.05 :=
  h.A

theorem range_B (h : Near d S) :
    Band (S 1) (1/2-0.05) (1/2+0.05) (1/2-0.05) (1/2+0.05) (-0.05) 0.05 :=
  h.B

theorem range_D (h : Near d S) :
    Band (S 3) (d.L-3/2-0.05) (d.L-3/2+0.05) (d.L-1/2-0.05) (d.L-1/2+0.05)
      (-0.05) 0.05 :=
  h.D

theorem range_E (h : Near d S) :
    Band (S 4) (d.L-1/2-0.05) (d.L-1/2+0.05) (d.L-1/2-0.05) (d.L-1/2+0.05)
      (-0.05) 0.05 :=
  h.E

theorem column (h : Near d S) :
    (S 3).x ≤ d.L-1.5 ∧
       ((S 3).x=d.L-1.5 → (S 4).x=d.L-1/2 ∧ (S 4).s=0) := by
  have l := range_D h
  have r := range_E h
  have k := flat (h.f.unit 4) r.tl r.th
  refine edge (P:=(S 3).x+1/2) (Q:=(S 3).y) (h.f.unit 3) k
    (h.f.sep _ _ (by decide)) (h.f.inside 4).2.1 ?_ ?_
  · have z := h.f.unit 3
    simp only [Sq.Has,abs_le]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [(abs_le.mp z.2).1,(abs_le.mp z.2).2,z.c_le]
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [l.xh,r.xl,l.yl,l.yh,r.yl,r.yh]

theorem row (h : Near d S) :
    (S 5).y ≤ d.L-1.5 ∧
       ((S 5).y=d.L-1.5 → (S 4).y=d.L-1/2 ∧ (S 4).s=0) := by
  have l := h.F
  have r := range_E h
  have k := flat (h.f.unit 4) r.tl r.th
  refine edge (P:=(S 5).x) (Q:=(S 5).y+1/2) (h.f.unit 5) k
    (h.f.sep _ _ (by decide)) (h.f.inside 4).2.2.2 ?_ ?_
  · have z := h.f.unit 5
    simp only [Sq.Has,abs_le]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [(abs_le.mp z.2).1,(abs_le.mp z.2).2,z.c_le]
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [l.yh,r.yl,l.xl,l.xh,r.xl,r.xh,d.rL.1,d.rL.2]

theorem slant_G (h : Near d S) : Slant (S 6) :=
  slant (h.f.unit _) (by linarith only [h.G.tl,(h.f.unit 6).c_pos])

theorem slant_I (h : Near d S) : Slant (S 7) :=
  slant (h.f.unit _) (by linarith only [h.I.tl,(h.f.unit 7).c_pos])

theorem slant_J (h : Near d S) : Slant (S 9) :=
  slant (h.f.unit _) (by linarith only [h.J.tl,(h.f.unit 9).c_pos])

theorem slant_K (h : Near d S) : Slant (S 10) := slant (h.f.unit _) h.K.tl

def radius : Nat → ℝ
  | 3 | 4 => 1.2
  | _ => 1.07

/- The near window and the four walls provide all bounds for the common
    argument. The two neighbours of E use the previous edge test as a wall. -/
set_option maxHeartbeats 4500000 in
private theorem windows (h : Near d S) (i : Fin 6) : Bounds S (table d S i) (radius i) := by
  have a := range_A h
  have b := range_B h
  have q := range_D h
  have u := h.f.inside 0
  have v := h.f.inside 1
  have w := h.f.inside 2
  have x := h.f.inside 3
  have y := h.f.inside 5
  fin_cases i <;> dsimp only [Bounds,table,radius,view,dx,dy] <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,by ring⟩
  all_goals
    linarith only [d.rL.1,d.rL.2,a.xl,a.xh,a.yl,a.yh,b.xl,b.xh,b.yl,b.yh,q.xl,q.xh,q.yl,q.yh,
      h.C.xl,h.C.xh,h.C.yl,h.C.yh,h.F.xl,h.F.xh,h.F.yl,h.F.yh,
      h.G.xl,h.G.xh,h.G.yl,h.G.yh,h.I.xl,h.I.xh,h.I.yl,h.I.yh,
      h.J.xl,h.J.xh,h.J.yl,h.J.yh,h.K.xl,h.K.xh,h.K.yl,h.K.yh,
      u.1,u.2.2.2,v.1,v.2.2.1,w.2.1,x.2.2.2,y.2.1,(column h).1,(row h).1,
      (h.f.unit 0).h_lo,(h.f.unit 1).h_lo,(h.f.unit 2).h_lo,(h.f.unit 3).h_lo,(h.f.unit 5).h_lo]

set_option maxHeartbeats 1200000 in
theorem stamped (h : Near d S) (i : Fin 6) : Stamped S (table d S i) := by
  have a := flat (h.f.unit 0) (range_A h).tl (range_A h).th
  have b := flat (h.f.unit 1) (range_B h).tl (range_B h).th
  have c := flat (h.f.unit 2) h.C.tl h.C.th
  have q := flat (h.f.unit 3) (range_D h).tl (range_D h).th
  have f := flat (h.f.unit 5) h.F.tl h.F.th
  have v := windows h i
  refine charge (table d S i) ?_ ?_ ?_ (show radius i ≤ 1.2 from by fin_cases i <;> norm_num [radius]) v
  · fin_cases i
    · exact slant_G h
    · exact slant_G h
    · exact slant_J h
    · exact slant_I h
    · exact slant_I h
    exact slant_K h
  · fin_cases i <;> first | exact a | exact b | exact c | exact q | exact f
  fin_cases i <;> dsimp only [table]
  · exact short (slant_G h) a (h.f.sep 6 0 (by decide))
  · exact short (slant_G h) q (h.f.sep 6 3 (by decide))
  · exact short (slant_J h) b (h.f.sep 9 1 (by decide))
  · exact fun _ _ => long (slant_I h) f (h.f.sep 7 5 (by decide)) h.I.tl h.I.th
      d.rL.2 (h.f.inside 5).2.1 h.I.xl (by linarith only [h.I.xh,h.F.xl])
        (by linarith only [h.I.yh,h.F.yl]) (by linarith only [h.I.yl,h.F.yh])
  · exact fun _ _ => long (slant_I h) c (h.f.sep 7 2 (by decide)) h.I.tl h.I.th
      d.rL.2 (h.f.inside 2).2.1 h.I.xl (by linarith only [h.I.xh,h.C.xl])
        (by linarith only [h.I.yh,h.C.yl]) (by linarith only [h.I.yl,h.C.yh])
  exact short (slant_K h) c (h.f.sep 10 2 (by decide))

end Domino.Eleven.Corner
