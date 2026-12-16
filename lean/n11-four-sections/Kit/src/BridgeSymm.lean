import ElevenFinal

noncomputable section
namespace S11.Trial.Bridge
open Tn5 Domino Domino.Eleven
variable {u v L : ℝ} {A B : Sq} {S : Fin 11 → Sq}

def turn (L : ℝ) (A : Sq) : Sq := ⟨L-A.y,A.x,A.c,A.s⟩

theorem axis_turn (L : ℝ) (g : A.Axis u v) : (turn L A).Axis (-v) u := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Sq.Axis, turn]

theorem axis_sw (g : A.Axis u v) : (Mark.sw A).Axis v u := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Sq.Axis, Mark.sw]

theorem w_turn (L u v : ℝ) (A : Sq) : (turn L A).w (-v) u = A.w u v := by
  simp only [turn,Sq.w]
  rw [show A.c * -v + A.s*u = -(A.c*v-A.s*u) by ring,abs_neg,
    show A.c*u-A.s * -v=A.c*u+A.s*v by ring,add_comm]

theorem w_sw (u v : ℝ) (A : Sq) : (Mark.sw A).w v u = A.w u v := by
  simp only [Mark.sw,Sq.w,neg_mul,←sub_eq_add_neg,sub_neg_eq_add]
  rw [add_comm]

theorem fam_turn (t : Family L L S) : Family L L (turn L ∘ S) := by
  refine ⟨t.unit,?_,?_⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := t.inside i
    change (S i).h ≤ L-(S i).y ∧ L-(S i).y+(S i).h ≤ L ∧ _
    exact ⟨by linarith,by linarith,a,b⟩
  intro i j hij
  obtain ⟨u,v,g,w⟩ := t.sep i j hij
  refine ⟨-v,u,g.imp (axis_turn L) (axis_turn L),?_⟩
  simp only [Along,Function.comp_apply,w_turn] at *
  simp only [turn]
  linarith

theorem fam_sw (t : Family L L S) : Family L L (Mark.sw ∘ S) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa only [Sq.Unit,Function.comp_apply,Mark.sw,neg_sq,abs_neg] using t.unit i
  · intro i
    obtain ⟨a,b,c,d⟩ := t.inside i
    simp only [Function.comp_apply,Mark.sw,Sq.h,abs_neg]
    exact ⟨c,d,a,b⟩
  intro i j hij
  obtain ⟨u,v,g,w⟩ := t.sep i j hij
  refine ⟨v,u,g.imp axis_sw axis_sw,?_⟩
  simp only [Along,Function.comp_apply,w_sw] at *
  simp only [Mark.sw]
  linarith

def go (L : ℝ) (k : Fin 4) (A : Sq) : Sq :=
  if k=0 then A else if k=1 then turn L A else if k=2 then turn L (turn L A)
  else turn L (turn L (turn L A))

def act (L : ℝ) (k : Fin 4) (b : Bool) (A : Sq) : Sq :=
  if b then Mark.sw (go L k A) else go L k A

theorem fam_act (t : Family L L S) (k : Fin 4) (b : Bool) :
    Family L L (act L k b ∘ S) := by
  have e : Family L L (go L k ∘ S) := by
    fin_cases k
    · exact t
    · exact fam_turn t
    · exact fam_turn (fam_turn t)
    exact fam_turn (fam_turn (fam_turn t))
  cases b
  · exact e
  exact fam_sw e

theorem act_eq (L : ℝ) (k : Fin 4) (b : Bool) (A : Sq) : D4 L k b A = act L k b A := by
  fin_cases k <;> cases b <;>
    simp [D4,offset,Mark.orientBy,Mark.orbit,Mark.spin,Mark.sw,act,go,turn] <;>
    (repeat' apply And.intro) <;> ring

theorem family_d4 (t : Family L L S) (k : Fin 4) (b : Bool) :
    Family L L (D4 L k b ∘ S) := by
  rw [show D4 L k b=act L k b from funext (act_eq _ _ _)]
  exact fam_act t k b

theorem perm_family (t : Family L L S) (σ : Equiv.Perm (Fin 11)) :
    Family L L (S ∘ σ) :=
  ⟨fun i => t.unit (σ i),fun i => t.inside (σ i),
   fun i j h => t.sep (σ i) (σ j) (σ.injective.ne h)⟩

end S11.Trial.Bridge
