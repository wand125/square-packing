import ElevenAngle

noncomputable section
namespace Domino.Eleven.Data
open Tn5
variable {a b : Sq} {x y : ℝ}

theorem Angle.dk (h : Angle a) (d : Data) : 0.038 ≤ d.delta a ∧ d.delta a ≤ 0.098 := by
  unfold delta
  constructor <;> linarith only [d.rc.1,d.rc.2,d.rs.1,d.rs.2,(h.ta d).1,(h.ta d).2]

theorem proj {a : Sq} {x X y Y t T : ℝ} (d : Data)
    (h : Band a x X y Y t T) (px : 0 ≤ x) (py : 0 ≤ y) :
    0.76399*x+0.64521*y ≤ d.U a ∧ d.U a ≤ 0.76401*X+0.64523*Y ∧
    0.76399*y-0.64523*X ≤ d.V a ∧ d.V a ≤ 0.76401*Y-0.64521*x := by
  have u := prod d.rc ⟨h.xl,h.xh⟩ (by norm_num) px
  have v := prod d.rs ⟨h.yl,h.yh⟩ (by norm_num) py
  have f := prod d.rc ⟨h.yl,h.yh⟩ (by norm_num) py
  have g := prod d.rs ⟨h.xl,h.xh⟩ (by norm_num) px
  exact ⟨add_le_add u.1 v.1,add_le_add u.2 v.2,sub_le_sub f.1 g.2,sub_le_sub f.2 g.1⟩

end Domino.Eleven.Data

namespace Domino.Eleven
open Tn5
variable {d : Data} {S : Fin 11 → Sq} (h : Near d S)
include h

theorem Near.a6 : Data.Angle (S 6) :=
  Data.angle (h.f.unit 6) h.G (by norm_num) (by norm_num)

theorem Near.a7 : Data.Angle (S 7) :=
  Data.angle (h.f.unit 7) h.I (by norm_num) (by norm_num)

theorem Near.a8 : Data.Angle (S 8) :=
  Data.angle (h.f.unit 8) h.P (by norm_num) (by norm_num)

theorem Near.a9 : Data.Angle (S 9) :=
  Data.angle (h.f.unit 9) h.J (by norm_num) (by norm_num)

theorem Near.a10 : Data.Angle (S 10) :=
  Data.angle (h.f.unit 10) h.K (by norm_num) (by norm_num)

end Domino.Eleven
