import TriMask
import TriQuick
import TriNat
import TriGuardSound

namespace S11.Tri
open S11.Trial

/-- An invalid result is recorded by a single bit. All slots and tags persist. -/
def Pack.write (s : Pack) (p : Nat) (B : Oct) : Pack :=
  if B.validB then
    {s with xl:=put s.xl p B.l, xu:=put s.xu p (limit-B.r),
            yb:=put s.yb p B.b, yu:=put s.yu p (limit-B.u),
            pl:=put s.pl p B.pl, pu:=put s.pu p (limit-B.pu),
            dl:=put s.dl p B.dl, du:=put s.du p (limit-B.du)}
  else {s with gone:=s.gone ||| (1 <<< signBit p)}

theorem write_size (s : Pack) (p : Nat) (B : Oct) : (s.write p B).m = s.m := by
  unfold Pack.write
  split <;> rfl

theorem write_other {n t p q : Nat} {s : Pack} {B : Oct} {a : Tile}
    (cell : s.cell n t q a) (ne : p ≠ q) :
    (s.write p B).cell n t q a := by
  unfold Pack.write
  split
  · simp only [Pack.cell,Pack.box,Pack.lo,Pack.hi,Pack.tag,read_put_other _ _ _ _ ne]
    exact cell
  · have e : signBit p ≠ signBit q := by unfold signBit lowBit; omega
    refine ⟨?_,cell.2⟩
    simp only [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_of_ne e,
      Bool.or_false,cell.1]

theorem write_here {n t p : Nat} {s : Pack} {B : Oct} {a : Tile}
    (cell : s.cell n t p a) (b : B.bound) (h : B.holds a) :
    (s.write p B).cell n t p a := by
  obtain ⟨l,r,d,u,v,w,z,k⟩ := b
  have lim : limit = 8388607 := rfl
  rw [Pack.write,if_pos ((Oct.valid_iff _).mpr (Oct.holds_valid h))]
  refine ⟨cell.1,cell.2.1,cell.2.2.1,?_⟩
  simp (disch := omega) only [Pack.box,read_put_self,Nat.sub_sub_self]
  exact h

def isActive (i : Nat) := Nat.blt i 12 && !(Nat.beq i 8)

theorem active_iff (i : Nat) : isActive i = true ↔ active 2 i := by
  change isActive i = true ↔ i < 12 ∧ i ≠ 8
  simp only [isActive,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',
    Bool.eq_false_iff,Nat.beq_eq,ne_eq]

def extra : Nat → Nat → Nat → Nat → Nat := fun i t _ _ => (0xbcf01f01f000bc0000008000bc2003003bc0 >>> (6*(2*i+t))) &&& 63
def localUpdate := postBox extra
def compareGroup := accelerated natProbe

/-- Every admissible configuration has a witness in every live pack. -/
structure Live (n : Nat) where
  out : Board
  pos : 0 < n
  cap : n ≤ 320
  kept : ∀ {x t}, Admitted Fits x t → Frame n x t out

def Command.result (e : Command) (n : Nat) (s : Board) :=
  if e.clip then localUpdate e.i ((s e.i).tag e.slot) n ((s e.i).lo e.slot) e.out else e.out

def Command.ok (e : Command) (n : Nat) (s : Board) :=
  let a := s e.i
  let p := e.slot
  let k := a.lo p
  let A := a.box p
  isActive e.i && isActive e.j && !(Nat.beq e.i e.j) && Nat.blt p a.m &&
  Nat.blt k n && Nat.beq (a.hi p) (k+1) && A.bounded && e.out.bounded &&
  A.restricts e.out && (e.result n s).bounded &&
  e.groups.all (Group.ok compareGroup n k A e.out) &&
  whole (s e.j) e.j (bits e.i (a.tag p)) e.groups

def Command.next (e : Command) (n : Nat) (s : Board) : Board :=
  let p := (s e.i).write e.slot (e.result n s)
  fun i => if Nat.beq e.i i then p else s i

theorem step_frame {e : Command} {n : Nat} {s : Board} {x t}
    (hn : 0 < n) (hu : n ≤ 320) (ok : e.ok n s = true)
    (legal : Admitted Fits x t) (frame : Frame n x t s) :
    Frame n x t (e.next n s) := by
  simp only [Command.ok,Bool.and_eq_true,active_iff,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,Nat.beq_eq,Nat.blt_eq,Oct.bounded_iff,Oct.restricts_iff,and_assoc] at ok
  obtain ⟨hi,hj,dif,_,hk,up,ba,br,tr,bt,ar,hc⟩ := ok
  intro i act
  unfold Command.next
  split
  · next eq =>
    rw [Nat.beq_eq] at eq
    subst i
    obtain ⟨p,hp,cell⟩ := frame _ hi
    refine ⟨p,by rw [write_size]; exact hp,?_⟩
    by_cases same : e.slot = p
    · subst p
      have angle := cell.2.2.1
      rw [up] at angle
      have pair := legal.2 _ _ hi hj dif
      have common : compatible e.i ((s e.i).tag e.slot) e.j (t e.j) := by
        rw [cell.2.1]; exact pair.1
      have q := whole_sound (accelerated_sound natProbe_sound) hn hu hk ba br tr angle cell.2.2.2 (frame _ hj)
        common pair.2 ar hc
      apply write_here cell bt
      unfold Command.result
      split
      · rw [cell.2.1]
        exact post_sound extra hi (legal.1 _ hi).1 hn hu hk br (legal.1 _ hi).2.1 angle q
      · exact q
    · exact write_other cell same
  · exact frame _ act

end S11.Tri
