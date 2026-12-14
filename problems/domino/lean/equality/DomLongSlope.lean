import DomSlope
import DomFamily

/-! Within a half strip there are no ties in the ordering of the centers.
After normalizing the horizontal coefficient, any separating normal
is represented by one unrestricted real slope. -/
noncomputable section
namespace Domino
open Tn5

variable {A B : Sq}

def upAt (Z : ℝ) (P : Sq) : Sq := ⟨P.x,Z-P.y,P.c,-P.s⟩
variable {Z W : ℝ} {ι : Type}
theorem gap_strip (zH : Z ≤ 5*Real.sqrt 2/2-1)
    (a : 1/2 ≤ A.y) (b : A.y ≤ Z/2) (g : 1/2 ≤ B.y) (h : B.y ≤ Z/2) :
    |B.y-A.y| < 1 := by
  rw [abs_lt]
  constructor <;> linarith only [zH,rtRange.2,a,b,g,h]

theorem upAt_unit (u : A.Unit) : (upAt Z A).Unit := by
  simpa only [upAt,Sq.Unit,neg_sq,abs_neg] using u

theorem upAt_h (P : Sq) : (upAt Z P).h = P.h := by
  simp only [upAt,Sq.h,abs_neg]

theorem upAt_sep (sep : Sep A B) : Sep (upAt Z A) (upAt Z B) := by
  obtain ⟨i,j,r,g⟩ := sep.mirror 0
  refine ⟨-i,-j,r.imp (fun a => a.neg) (fun b => b.neg),?_⟩
  unfold Along at *
  rw [Sq.w_neg,Sq.w_neg]
  have ea : (upAt Z A).w i j = (A.mirror 0).w i j := rfl
  have eb : (upAt Z B).w i j = (B.mirror 0).w i j := rfl
  rw [ea,eb]
  simp only [upAt,Sq.mirror] at *
  linarith

theorem upAt_frame {S : ι → Sq} (f : Family W Z S) : Family W Z (fun i => upAt Z (S i)) := by
  refine ⟨fun i => upAt_unit (f.unit i),?_,fun i j n => upAt_sep (f.sep i j n)⟩
  intro i
  rw [upAt_h]
  obtain ⟨l,r,b,t⟩ := f.inside i
  exact ⟨l,r,by change _ ≤ Z-(S i).y; linarith,by change Z-(S i).y+_ ≤ Z; linarith⟩

end Domino
