import ElevenCornerFrame

noncomputable section
namespace Domino.Eleven.Corner
open Tn5

variable {a b : Sq} {d : Data} {S : Fin 11 → Sq}

private theorem rot_x (d : Data) (u v x y : ℝ) :
    dx (d.tilted u v) x y = d.c*x+d.s*y-u := by
  have e := (d.polar u v).1
  unfold Data.U at e
  change d.c*(x-(d.tilted u v).x)+d.s*(y-(d.tilted u v).y) = _
  linarith only [e]

private theorem rot_y (d : Data) (u v x y : ℝ) :
    dy (d.tilted u v) x y = d.c*y-d.s*x-v := by
  have e := (d.polar u v).2
  unfold Data.V at e
  change d.c*(y-(d.tilted u v).y)-d.s*(x-(d.tilted u v).x) = _
  linarith only [e]

structure Exact (d : Data) (S : Fin 11 → Sq) : Prop where
  go_ : dy (S 6) 1 (d.L-1) = 1/2
  gq : dx (S 6) (d.L-2) (d.L-1) = 1/2
  nj : -dx (S 9) 1 1 = 1/2
  im : dx (S 7) (d.L-1) (d.L-2) = 1/2
  ti : -dy (S 7) (d.L-1) ((S 2).y+1/2) = 1/2
  kz : dx (S 10) (d.L-1) ((S 2).y-1/2) = 1/2

theorem exact_of_core (z : Core d S) : Exact d S := by
  constructor
  all_goals
    simp [z.G,z.I,z.J,z.K,z.C,Data.pose,rot_x,rot_y,Data.upright,
      Data.v,Data.u,Data.k,Data.Dm]
  all_goals linarith only [d.top,d.point]

end Domino.Eleven.Corner

/-! Six virtual contact points and recovery of all upright neighbours. -/
namespace Domino.Eleven
open Tn5

variable {d : Data} {S : Fin 11 → Sq}

theorem six (h : Near d S) : Six d S := by
  have p := Corner.stamped h
  refine ⟨(p 0).1,(p 1).1,?_,(p 3).1,?_,(p 5).1⟩
  · linarith only [show 1/2 ≤ -dx (S 9) 1 1 from (p 2).1]
  linarith only [show 1/2 ≤ -dy (S 7) (d.L-1) ((S 2).y+1/2) from (p 4).1]

theorem restore (h : Near d S) (a : Core d S) : S = d.pose := by
  have q := Corner.exact_of_core a
  have gA : S 0 = d.pose 0 := (Corner.stamped h 0).2 q.go_
  have gD : S 3 = d.pose 3 := (Corner.stamped h 1).2 q.gq
  have gB : S 1 = d.pose 1 := (Corner.stamped h 2).2 q.nj
  have gF : S 5 = d.pose 5 := (Corner.stamped h 3).2 q.im
  have gC : S 2 = d.pose 2 := by
    have e : S 2 = Data.upright (d.L-1/2) (S 2).y := (Corner.stamped h 5).2 q.kz
    rw [a.C] at e
    exact e
  have xd : (S 3).x = d.L-1.5 := by
    rw [gD]
    change d.L-3/2 = _
    ring
  have yf : (S 5).y = d.L-1.5 := by
    rw [gF]
    change d.L-3/2 = _
    ring
  obtain ⟨xE,sE⟩ := (Corner.column h).2 xd
  have yE := ((Corner.row h).2 yf).1
  have gE : S 4 = d.pose 4 := Corner.same_pose (h.f.unit 4) xE yE sE
  obtain ⟨_,gG,gI,gP,gJ,gK⟩ := a
  funext i
  fin_cases i <;> assumption

end Domino.Eleven
