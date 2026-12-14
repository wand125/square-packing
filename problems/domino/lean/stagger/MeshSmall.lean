import MeshExact

/-! One central horizontal row for heights strictly less than two. -/
noncomputable section
namespace Stagger
variable {m n : ℕ} {a p W H c s e : ℝ} {P : Square}

theorem sides (ha : 0 < a) (sub : P.box a ⊆ Rectangle W H) : a ≤ W ∧ a ≤ H := by
  obtain ⟨l,r,b,t⟩ := walls ha sub
  have g := mul_le_mul_of_nonneg_left (halflo P.unit) ha.le
  exact ⟨by linarith only [l,r,g],by linarith only [b,t,g]⟩

theorem small_width {ι : Type} [Fintype ι] (ha : 0 < a) (thin : W < a)
    {S : ι → Square} (pack : Packing a W H S) : Fintype.card ι = 0 := by
  have idx : IsEmpty ι := ⟨fun i => (not_le_of_gt thin) (sides ha (pack.1 i)).1⟩
  exact Fintype.card_eq_zero

theorem dn1_to_2 (ha : 0 < a) (p : 1 ≤ n) (b : n ≤ 2) : IsLeast (DominoSides a n) a := by
  constructor
  · apply grid_upper (m:=2) (k:=1) ha _ _ (by omega)
    · push_cast; linarith only
    · simp
  · rintro L ⟨S,t⟩
    exact (sides ha (t.1 ⟨0,by omega⟩)).2

theorem central_range (t : c^2+s^2=1) (p1 : p ≤ 4/5) (u : |e| < 1-h c s) :
    Range p c s e := by
  refine ⟨by linarith only [u,halflo t],?_⟩
  have lo : 1 ≤ |c|+|s| := by unfold h at *; linarith only [show 1/2 ≤ (|c|+|s|)/2 from halflo t]
  have v : |c|^2+|s|^2 = 1 := by rw [sq_abs,sq_abs,t]
  have hi : |c|+|s| ≤ 3/2 := by nlinarith only [v,sq_nonneg (|c|-|s|)]
  have f : (4/5)*|c| * |s| ≤ |c|+|s|-1 := by
    linarith only [v,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  unfold h at *
  linarith only [u,f,mul_le_mul_of_nonneg_right p1 (mul_nonneg (abs_nonneg c) (abs_nonneg s))]

theorem one_mark (m2 : 2 ≤ m) (ha : 0 < a) (p0 : 0 < p) (p1 : p ≤ 4/5)
    (w : a*p*m = W) (z : H < 2*a) (sub : P.box a ⊆ Rectangle W H) :
    ∃ i : Fin (m-1), mark a p (i.val+1) (H/(2*a)) ∈ interior (P.box a) := by
  obtain ⟨le,ri,bo,top⟩ := walls ha sub
  have h1 : h P.c P.s ≤ p*(P.x/(a*p)) := by
    rw [show p*(P.x/(a*p)) = P.x/a by field_simp]
    exact (le_div_iff₀ ha).mpr (by linarith only [le])
  have h2 : h P.c P.s ≤ p*((m:ℝ)-P.x/(a*p)) := by
    rw [show p*((m:ℝ)-P.x/(a*p))=(a*p*m-P.x)/a by field_simp]
    exact (le_div_iff₀ ha).mpr (by linarith only [ri,w])
  have gap : |H/(2*a)-P.y/a| < 1-h P.c P.s := by
    rw [show H/(2*a)-P.y/a = (H/2-P.y)/a by field_simp,abs_div,abs_of_pos ha,
      div_lt_iff₀ ha,abs_lt]
    exact ⟨by linarith only [top,z],by linarith only [bo,z]⟩
  obtain ⟨i,ip,im,r⟩ := strip_A_range m2 P.unit p0 (by linarith only [p1]) h1 h2
    (central_range P.unit p1 gap) gap
  refine ⟨⟨i-1,by omega⟩,?_⟩
  change mark a p (((i-1:ℕ):ℝ)+1) _ ∈ _
  rw [Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one,sub_add_cancel]
  exact inside_mark ha p0 r

theorem central_bound {ι : Type} [Fintype ι] (m2 : 2 ≤ m) (ha : 0 < a)
    (w : W ≤ 4/5*(a*m)) (z : H < 2*a)
    (S : ι → Square) (pack : Packing a W H S) : Fintype.card ι ≤ m-1 := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i⟩ := h
    have pos := width_pos ha (pack.1 i)
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    let p := W/(a*m)
    have p0 : 0 < p := by unfold p; positivity
    have p1 : p ≤ 4/5 := (div_le_iff₀ (by positivity : 0 < a*m)).mpr w
    have eq : a*p*m = W := by unfold p; field_simp
    have hit (u : ι) := one_mark m2 ha p0 p1 eq z (pack.1 u)
    choose t ht using hit
    have inj : Function.Injective t := by
      intro i j e
      by_contra ne
      have v := ht i
      rw [e] at v
      exact Set.disjoint_left.mp (pack.2 i j ne) v (ht j)
    have le := Fintype.card_le_of_injective t inj
    rwa [Fintype.card_fin] at le

theorem dn5_to_8 (ha : 0 < a) (p : 5 ≤ n) (b : n ≤ 8) : IsLeast (DominoSides a n) (2*a) := by
  constructor
  · apply grid_upper (m:=4) (k:=2) ha _ _ (by omega)
    · push_cast; linarith only
    · push_cast; linarith only
  · rintro L ⟨S,pack⟩
    by_contra! small
    have w : 2*L ≤ 4/5*(a*(5:ℕ)) := by push_cast; linarith only [small]
    have le := central_bound (m:=5) (by decide) ha w small S pack
    rw [Fintype.card_fin] at le
    omega

end Stagger
