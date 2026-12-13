import GridBound

/-! Positive dilations preserve containment and interior disjointness. -/
noncomputable section
namespace EquiGrid

def enlarge (a : ℝ) (P : Square) : Square :=
  ⟨a*P.x,a*P.y,P.c,P.s,P.unit⟩

def contract (a : ℝ) (p : ℝ × ℝ) := (p.1/a,p.2/a)

theorem unscale {a : ℝ} (ha : 0 < a) {P : Square} {p : ℝ × ℝ}
    (f : p ∈ (enlarge a P).box a) : contract a p ∈ P.box 1 := by
  have t {u v : ℝ} (h : |u*(p.1-a*P.x)+v*(p.2-a*P.y)| ≤ a/2) :
      |u*(p.1/a-P.x)+v*(p.2/a-P.y)| ≤ 1/2 := by
    rw [show u*(p.1/a-P.x)+v*(p.2/a-P.y) =
      (u*(p.1-a*P.x)+v*(p.2-a*P.y))/a by field_simp,
      abs_div,abs_of_pos ha,div_le_iff₀ ha]
    linarith only [h]
  exact ⟨t (u:=P.c) (v:=P.s) f.1,t (u:=-P.s) (v:=P.c) f.2⟩

theorem unscale_interior {a : ℝ} (ha : 0 < a) {P : Square} {p : ℝ × ℝ}
    (f : p ∈ interior ((enlarge a P).box a)) :
    contract a p ∈ interior (P.box 1) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun z => (a*z.1,a*z.2)
  have c : Continuous g := by unfold g; fun_prop
  have u : g ⁻¹' interior ((enlarge a P).box a) ⊆ P.box 1 := by
    intro z h
    have t := unscale (P:=P) (p:=g z) ha (interior_subset h)
    simpa only [g,contract,mul_div_cancel_left₀ _ ha.ne',Prod.mk.eta] using t
  apply interior_maximal u (isOpen_interior.preimage c)
  change g (contract a p) ∈ interior ((enlarge a P).box a)
  simpa only [g,contract,mul_div_cancel₀ _ ha.ne',Prod.mk.eta] using f

theorem scaled {ι : Type} {L a U : ℝ} (ha : 0 < a)
    {T : ι → Square} (t : Packing 1 L T) (v : a*L ≤ U) :
    Packing a U (fun i => enlarge a (T i)) := by
  constructor
  · intro i p f
    obtain ⟨u,w,r⟩ := t.1 i (unscale ha f)
    simp only [contract] at u w r
    field_simp at u w r
    exact ⟨by linarith,by linarith,by linarith only [r,mul_le_mul_of_nonneg_left v qpos.le]⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro p h k
    exact Set.disjoint_left.mp (t.2 i j ne) (unscale_interior ha h) (unscale_interior ha k)

end EquiGrid
