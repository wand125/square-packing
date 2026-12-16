import TriWords
import TriOct
import TriDigitWrite

namespace S11.Tri
open S11.Trial

def Pack.cell (s : Pack) (n t p : Nat) (a : Tile) : Prop :=
  s.gone.testBit (signBit p) = false ∧ s.tag p = t ∧
    a.band n (s.lo p) (s.hi p) ∧ (s.box p).holds a

def Pack.admits (s : Pack) (n t : Nat) (a : Tile) : Prop :=
  ∃ p, p < s.m ∧ s.cell n t p a

def Frame (n : Nat) (x : Nat → Tile) (t : Nat → Nat) (s : Board) : Prop :=
  ∀ i, active 2 i → (s i).admits n (t i) (x i)

def needed (s : Pack) (j allow : Nat) :=
  let all := ones s.m * guardValue
  let chooseTag := fun t => if Nat.beq (allow &&& bits j t) 0 then 0 else all
  selectLow s.c0 (chooseTag 0) (chooseTag 1)

def mask (s : Pack) (w : Nat) (g : Group) :=
  enough s.kl w g.l &&& enough s.ku w (limit-g.h) &&&
  enough s.xl w g.box.l &&& enough s.xu w (limit-g.box.r) &&&
  enough s.yb w g.box.b &&& enough s.yu w (limit-g.box.u) &&&
  enough s.pl w g.box.pl &&& enough s.pu w (limit-g.box.pu) &&&
  enough s.dl w g.box.dl &&& enough s.du w (limit-g.box.du)

def masks (s : Pack) (w : Nat) : List Group → Nat
  | [] => 0
  | g::rest => mask s w g ||| masks s w rest

def whole (s : Pack) (j allow : Nat) (gs : List Group) :=
  let need := needed s j allow
  Nat.beq ((masks s (ones s.m) gs ||| s.gone) &&& need) need

def Group.ok (f : Test) (n k : Nat) (A R : Oct) (g : Group) :=
  Nat.blt g.l g.h && Nat.ble g.h n && g.box.bounded && f n k g.l g.h A g.box R

theorem select_low (p i x y : Nat) :
    (selectLow p x y).testBit (signBit i) =
      if i < p then x.testBit (signBit i) else y.testBit (signBit i) := by
  simp only [select_bit, show signBit i < lowBit p ↔ i < p by unfold signBit lowBit; omega]

theorem need_hit {s : Pack} {i j t p : Nat} (hi : p < s.m)
    (ok : compatible i t j (s.tag p)) :
    (needed s j (bits i t)).testBit (signBit p) = true := by
  unfold compatible Pack.tag at ok
  simp only [needed,select_low]
  simp only [Nat.blt_eq] at ok
  split at ok <;> rename_i e
  · rw [if_pos e,if_neg (fun bad => ok (Nat.beq_eq.mp bad)),guard_bit hi]
  rw [if_neg e,if_neg (fun bad => ok (Nat.beq_eq.mp bad)),guard_bit hi]

theorem masks_hit {s : Pack} {w i : Nat} {gs : List Group}
    (h : (masks s w gs).testBit i = true) :
    ∃ g ∈ gs, (mask s w g).testBit i = true := by
  induction gs with
  | nil => simp [masks] at h
  | cons g gs ih =>
    rw [masks,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with p|p
    · exact ⟨g,List.mem_cons_self,p⟩
    obtain ⟨a,ha,v⟩ := ih p
    exact ⟨a,List.mem_cons_of_mem _ ha,v⟩

theorem upper_hit {m p v b : Nat} (hi : p < m)
    (pass : (enough v (ones m) (limit-b)).testBit (signBit p) = true) :
    limit - readDigit v p ≤ b := by
  have h := enough_sound hi pass (Nat.sub_le ..)
  omega

theorem mask_sound {s : Pack} {n t p : Nat} {b : Tile} {g : Group}
    (hi : p < s.m) (cell : s.cell n t p b) (hl : g.l ≤ limit) (hb : g.box.bound)
    (hit : (mask s (ones s.m) g).testBit (signBit p) = true) :
    b.band n g.l g.h ∧ g.box.holds b := by
  simp only [mask,Nat.testBit_and,Bool.and_eq_true,and_assoc] at hit
  obtain ⟨kl,ku,xl,xu,yb,yu,pl,pu,dl,du⟩ := hit
  obtain ⟨_,_,⟨l,h⟩,box⟩ := cell
  obtain ⟨bl,_,bb,_,bp,_,bd,_⟩ := hb
  refine ⟨⟨le_trans (Nat.cast_le.mpr (enough_sound hi kl hl)) l, le_trans h
    (Nat.cast_le.mpr (upper_hit hi ku))⟩,Oct.holds_of_tight box (Or.inr ?_)⟩
  exact ⟨enough_sound hi xl (bl.trans (by decide)),upper_hit hi xu,
    enough_sound hi yb (bb.trans (by decide)),upper_hit hi yu,
    enough_sound hi pl (bp.trans (by decide)),upper_hit hi pu,
    enough_sound hi dl (bd.trans (by decide)),upper_hit hi du⟩

theorem whole_sound {test : Test} (rule : PairSound test)
    {s : Pack} {n k i t j u : Nat} {gs : List Group} {A R : Oct} {a b : Tile}
    (hn : 0 < n) (hu : n ≤ 320) (hk : k < n)
    (ha : A.bound) (hr : R.bound) (ht : A.tight R)
    (angle : a.band n k (k+1)) (box : A.holds a)
    (hs : s.admits n u b) (agree : compatible i t j u) (sep : apart a b)
    (ar : gs.all (Group.ok test n k A R) = true)
    (hc : whole s j (bits i t) gs = true) : R.holds a := by
  obtain ⟨p,hp,cell⟩ := hs
  have chosen := need_hit (s:=s) hp (cell.2.1.symm ▸ agree : compatible i t j (s.tag p))
  have h := congrArg (fun v => Nat.testBit v (signBit p)) (Nat.beq_eq.mp hc)
  have bit : (masks s (ones s.m) gs).testBit (signBit p) = true := by
    simpa only [Nat.testBit_and,Nat.testBit_or,chosen,cell.1,Bool.or_false,Bool.and_true] using h
  obtain ⟨g,mem,hit⟩ := masks_hit bit
  have pass := List.all_eq_true.mp ar g mem
  simp only [Group.ok,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Oct.bounded_iff,and_assoc] at pass
  obtain ⟨lh,x,y,z⟩ := pass
  obtain ⟨band,hb⟩ := mask_sound hp cell (by unfold limit; omega) y hit
  exact rule hn hu hk lh x ha y hr ht angle band box hb sep z

end S11.Tri
