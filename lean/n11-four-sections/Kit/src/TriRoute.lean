import TriTransition
import GeoInit

namespace S11.Tri
open S11.Trial

theorem lands_sound {s : Pack} {p n k t : Nat} {A : Oct} {x : Tile}
    (a : x.band n k (k+1)) (b : A.holds x) (pass : lands s p t k A = true) :
    s.admits n t x := by
  simp only [lands,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',Nat.beq_eq,and_assoc] at pass
  obtain ⟨hi,alive,tag,lo,up,h⟩ := pass
  refine ⟨p,hi,alive,tag,?_,Oct.holds_of_tight b ((Oct.restricts_iff _ _).mp h)⟩
  rw [lo,up]; exact a

theorem drop_empty {A : Oct} {p : Bool} {x : Tile} (b : A.holds x)
    (ok : (!A.validB || p) = true) : p = true := by
  simpa only [(Oct.valid_iff A).mpr (Oct.holds_valid b),Bool.not_true,Bool.false_or] using ok

theorem localChain_sound
    {i t n k : Nat} {x : Tile} (hi : active 2 i) (ht : t < countTag i)
    (hn : 0 < n) (hu : n ≤ 320) (hk : k < n)
    (f : Fits i t x) (a : x.band n k (k+1))
    {s : Pack} {pos times mask : Nat} {A : Oct}
    (b : A.holds x) (ok : localChain s pos i t n k mask times A = true) :
    s.admits n t x := by
  induction times generalizing A with
  | zero =>
    rw [localChain] at ok
    have q := screen_sound (mask:=mask) hi ht hn hu hk f a b
    exact lands_sound a q (drop_empty q (drop_empty b ok))
  | succ times ih =>
    rw [localChain] at ok
    have pass := drop_empty b ok
    rw [Bool.and_eq_true,Oct.bounded_iff] at pass
    exact ih (post_sound extra hi ht hn hu hk pass.1 f a b) pass.2

theorem place_sound
    {i t n k : Nat} {x : Tile} (hi : active 2 i) (ht : t < countTag i)
    (hn : 0 < n) (hu : n ≤ 320) (hk : k < n)
    (f : Fits i t x) (a : x.band n k (k+1))
    {s : Pack} {base : Nat} {parent : Option Oct}
    (b : ∀ A, parent = some A → A.holds x)
    (ok : place s base i t n k parent = true) : s.admits n t x := by
  let B := startBox i t n k
  let A := match parent with | none => B | some P => Init.meet B P.rect
  let count := cuts i parent + 1
  have hr := start_sound hi ht hn hu hk f a
  have ha : A.holds x := by
    unfold A
    cases he : parent with
    | some old => exact Init.meet_of hr (b old he).1
    | none => exact hr
  have hc : 0 < count := Nat.succ_pos _
  obtain ⟨j,hj,hx⟩ := has_slice ha hc
  have chk : (List.range count).all (fun q => transfer s s.schedule base count q i t n k (slice A count q) parent) = true := by
    change (!Init.valid A || (List.range count).all _) = true at ok
    simpa only [Init.valid_of ha,Bool.not_true,Bool.false_or] using ok
  have e := List.all_eq_true.mp chk j (List.mem_range.mpr hj)
  simp only [transfer,Bool.and_eq_true,Nat.ble_eq] at e
  obtain ⟨⟨⟨⟨l,r⟩,d⟩,u⟩,run⟩ := e
  have box := Oct.rectify_of ⟨l,r,d,u⟩ hx
  refine localChain_sound hi ht hn hu hk f a ?_ run
  cases he : parent with
  | none => exact box
  | some old => exact Oct.meet_of box (b old he)

def firstStage (n : Nat) (s : Board) (hn : 0 < n) (hu : n ≤ 320)
    (ok : (entryWork n s).done) : Live n := by
  refine ⟨s,hn,hu,?_⟩
  intro x t hc i hi
  obtain ⟨ht,f,angle⟩ := hc.1 i hi
  obtain ⟨k,hk,band⟩ := base_band hn angle
  have len : k+n*t i < (entryWork n s).len i := by
    change k+n*t i < n*countTag i
    have h : n*(t i+1) ≤ n*countTag i := Nat.mul_le_mul_left _ ht
    rw [Nat.mul_succ] at h
    omega
  have run := Work.get ok hi.1 len
  simp only [entryWork,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hk,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk] at run
  exact place_sound hi ht hn hu hk f band
    (parent:=none) (fun _ h => by contradiction) run

def doubled {n : Nat} (prev : Live n) (w : Board) (hu : n+n ≤ 320)
    (ok : (doubleWork n prev.out w).done) : Live (n+n) := by
  have hn := prev.pos
  refine ⟨w,by omega,hu,?_⟩
  intro x t hc i hi
  obtain ⟨j,hj,alive,tag,band,hb⟩ := prev.kept hc i hi
  have raw := Work.get ok hi.1 (j:=j) hj
  simp only [doubleWork,alive,Bool.false_or,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,tag] at raw
  obtain ⟨⟨⟨hk,h⟩,L⟩,R⟩ := raw
  rw [h] at band
  have b : ∀ A, some ((prev.out i).box j) = some A → A.holds (x i) := by
    intro A e; rw [← Option.some.inj e]; exact hb
  rcases double_band band with al|ar
  · exact place_sound hi (hc.1 _ hi).1 (by omega) hu (by omega)
      (hc.1 _ hi).2.1 al b L
  · exact place_sound hi (hc.1 _ hi).1 (by omega) hu (by omega)
      (hc.1 _ hi).2.1 ar b R

theorem terminal {n : Nat} (z : Live n) (ok : (finalWork n z.out).done) : Resolved Fits := by
  intro x t a i hi
  obtain ⟨p,hp,alive,_,band,box⟩ := z.kept a i hi
  have ck := Work.get ok hi.1 (j:=p) hp
  simp only [finalWork,alive,Bool.false_or,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at ck
  obtain ⟨⟨hk,h⟩,pass⟩ := ck
  rw [h] at band
  dsimp only [Init.finish] at pass
  simp only [Bool.and_eq_true] at pass
  exact ⟨Init.loc_of box.1 pass.1.1,Init.tilt_of z.pos hk band pass.1.2 pass.2⟩

end S11.Tri
