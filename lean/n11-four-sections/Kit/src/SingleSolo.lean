import ElevenSymm

noncomputable section
namespace S11.Single
open Tn5 Domino Domino.Eleven Domino.Eleven.Mark
variable {a : Sq} {z : Label} {S : Fin 11 → Sq} {f : Fin 11 → Label}

def W : Pt := (diag,0.810)
def I : Pt := (1.70,1.70)
def dot (z : Label) := turn z.2 (![C,W,I] z.1)
def holds (a : Sq) (z : Label) := hit a (dot z)

theorem unique_hit (h : Family cap cap S) {i j : Fin 11}
    (x : holds (S i) z) (y : holds (S j) z) : i=j := by
  by_contra e
  exact (h.sep i j e).out (h.unit i) (h.unit j) (Sq.Inn.has x) y

theorem ro_dot (z : Label) : dot (ro z) = rot (dot z) := by
  rcases z with ⟨i,j⟩
  fin_cases j
  all_goals first | rfl | exact (rot_four _).symm

theorem spin_iff : holds (spin a) (ro z) ↔ holds a z := by
  unfold holds
  rw [ro_dot]
  let p := dot z
  change hit (spin a) (rot p) ↔ hit a p
  simp only [hit,spin,rot,Sq.Inn]
  rw [show a.c*(cap-p.2-(cap-a.y))+a.s*(p.1-a.x) =
      -(a.c*(p.2-a.y)-a.s*(p.1-a.x)) by ring,abs_neg,
    show a.c*(p.1-a.x)-a.s*(cap-p.2-(cap-a.y)) =
      a.c*(p.1-a.x)+a.s*(p.2-a.y) by ring,and_comm]

theorem sw_iff : holds (sw a) (tr z) ↔ holds a z := by
  have t : dot (tr z) = ((dot z).2,(dot z).1) := by
    rcases z with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [dot,tr,turn,rot,W,I,C,low,cap,diag] <;> rfl
  unfold holds
  rw [t]
  simp only [hit,sw,Sq.Inn,neg_mul,sub_neg_eq_add,← sub_eq_add_neg,and_comm]

theorem in_box (h : Family cap cap S) (i : Fin 11) : InBox (S i) :=
  ⟨h.unit i,(h.inside i).1,(h.inside i).2.1,(h.inside i).2.2.1,(h.inside i).2.2.2⟩

theorem sw_box (u : InBox a) : InBox (sw a) := by
  have h : (sw a).h = a.h := by simp [sw,Sq.h]
  refine ⟨?_,by rw [h]; exact u.yl,by rw [h]; exact u.yh,
    by rw [h]; exact u.xl,by rw [h]; exact u.xh⟩
  simpa only [sw,Sq.Unit,neg_sq,abs_neg] using u.unit

private def dark (a : Sq) := ∀ z, ¬holds a z

private theorem dark.rotated (m : dark a) : dark (spin a) := by
  intro z p
  obtain ⟨z,rfl⟩ := ro_bij.surjective z
  exact m z (spin_iff.mp p)

private theorem dark.swapped (m : dark a) : dark (sw a) := by
  intro z p
  obtain ⟨z,rfl⟩ := tr_bij.surjective z
  exact m z (sw_iff.mp p)

/- Four fixed points suffice in the lower half of the southwest quadrant.
    Exterior to the wall strip, two short triangles share W and I. -/
set_option maxHeartbeats 900000 in
private theorem wedge (u : InBox a) (m : dark a) (x : a.x ≤ diag) (y : a.y ≤ a.x) :
    False := by
  have l : low < a.y := lt_of_not_ge fun v =>
    bottom u.unit u.xl u.yl x v (m (0,0)) (m (1,0))
  have n : ¬hit a I := m (2,0)

  rcases le_total a.y 1.70 with h|h
  · have w : ¬hit a W := m (1,0)
    have t : short W I := by norm_num [short,W,diag,I]
    -- Signed areas at the shared edge WI. A positive linear form on all
    -- three vertices is impossible: the centre is their weighted average.
    unfold low at l
    unfold diag at x
    rcases le_total (0.89*(a.x-1.938542)+0.238542*(a.y-0.810)) 0 with e|e
    · obtain ⟨i,j,c,p,r⟩ := triangle u.unit (p:=C) (by norm_num [short,C,W,diag,low])
        t (by norm_num [short,C,I,low]) (m (0,0)) w n
      simp only [X,Y,C,W,I,low,diag] at c p r
      have pos : 0 < 0.939542*(a.y-0.999)+0.189*(a.x-0.999) := by linarith only [l,y]
      linarith only [mul_nonpos_of_nonpos_of_nonneg e c.le,
        mul_nonneg (sub_nonneg.mpr y) p.le,mul_pos pos r]
    obtain ⟨i,j,p,r,s⟩ := triangle u.unit (r:=rot I) t
      (by norm_num [short,I,rot,cap]) (by norm_num [short,W,I,rot,cap,diag]) w n (m (2,1))
    simp only [X,Y,W,I,rot,diag,cap] at p r s
    have pos : 0 < 0.238542*(a.y-0.810)+0.89*(1.938542-a.x) := by linarith only [l,x]
    linarith only [mul_nonneg (sub_nonneg.mpr h) p.le,mul_pos pos r,mul_nonneg e s.le]
  apply n
  unfold diag at x
  refine point28 (x:=1.70) (y:=1.70) u.unit ?_ ?_ <;>
    rw [abs_le] <;> constructor <;> linarith only [x,y,h]

private theorem quadrant (u : InBox a) (m : dark a) (x : a.x ≤ diag) (y : a.y ≤ diag) :
    False := by
  rcases le_total a.y a.x with h|h
  · exact wedge u m x h
  exact wedge (sw_box u) m.swapped y h

private theorem southern (u : InBox a) (m : dark a) (y : a.y ≤ diag) : False := by
  rcases le_total a.x diag with h|h
  · exact quadrant u m h y
  refine quadrant (sw_box u).rotate m.swapped.rotated ?_ y
  change cap-a.x ≤ diag
  unfold cap diag at *
  linarith only [h]

theorem chooseHit (u : InBox a) : ∃ z, holds a z := by
  by_contra n
  have m : dark a := fun z h => n ⟨z,h⟩
  rcases le_total a.y diag with h|h
  · exact southern u m h
  apply southern u.rotate.rotate m.rotated.rotated
  change cap-a.y ≤ diag
  unfold cap diag at *
  linarith only [h]

end S11.Single
