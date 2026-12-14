import Sqpack.Rect4Lower

namespace SquarePacking

set_option maxHeartbeats 450000

/-! ## Constructions -/

/-- Widening the box keeps a packing. -/
lemma RectPacks.mono {n : ℕ} {w h w' : ℝ} (hp : RectPacks n w h) (hw : w ≤ w') : RectPacks n w' h := by
  obtain ⟨ctr, ang, hin, hd⟩ := hp
  refine ⟨ctr, ang, fun i p hp => ?_, hd⟩
  have := hin i hp
  simp only [rbox, Set.mem_setOf_eq] at this ⊢
  exact ⟨this.1, by linarith [this.2.1], this.2.2⟩

/-- Horizontal extent of an open tilted unit square: `|p₁ - c₁| < (C + S)/2`. -/
lemma sqInt_x {c p : ℝ × ℝ} {θ C S : ℝ} (hcos : Real.cos θ = C) (hsin : Real.sin θ = S)
    (hC : 0 < C) (hS : 0 < S) (hCS : C ^ 2 + S ^ 2 = 1) (h : p ∈ sqInt c θ 1) :
    c.1 - (C + S) / 2 < p.1 ∧ p.1 < c.1 + (C + S) / 2 := by
  obtain ⟨h1, h2⟩ := h
  simp only [coord, hcos, hsin] at h1 h2
  rw [abs_lt] at h1 h2
  have e : p.1 - c.1 = C * ((p.1 - c.1) * C + (p.2 - c.2) * S) - S * (-(p.1 - c.1) * S + (p.2 - c.2) * C) := by
    linear_combination (-(p.1 - c.1)) * hCS
  constructor <;> nlinarith [mul_lt_mul_of_pos_left h1.1 hC, mul_lt_mul_of_pos_left h1.2 hC,
    mul_lt_mul_of_pos_left h2.1 hS, mul_lt_mul_of_pos_left h2.2 hS]

/-- **Friedman's packing** (piece of `S₃`, mostly Morandi): uprights in two opposite corners, two squares at
tilt `t` (`(C, S) = (cos t, sin t)`) between them, one on the ceiling against the left upright's corner, one
on the floor against the right upright's corner, edge to edge.  It needs width
`L(t, H) = 2 + (1 - 2(H - k - 1)S)/C + (1 - (H - 2k)C)/S`; valid whenever that is below `4`. -/
theorem rect4_friedman {C S H L : ℝ} (hC : 0 < C) (hS : 0 < S) (hCS : C ^ 2 + S ^ 2 = 1) (hH : H < 2)
    (hL : 2 * C * (S - C) + 2 * (1 + C + S - H) + C ^ 2 * H ≤ S * C * L) (hL4 : L < 4) :
    RectPacks 4 L H := by
  set k := (C + S) / 2 with hk
  set xb := 1 + (1 / 2 - (H - k - 1) * S) / C with hxb
  set L0 := 2 * xb + (1 - (H - 2 * k) * C) / S with hL0
  have hxbC : C * xb = C + 1 / 2 - (H - k - 1) * S := by simp only [hxb]; field_simp; ring
  have hL0S : S * L0 = 2 * S * xb + 1 - (H - 2 * k) * C := by simp only [hL0]; field_simp; ring
  have hSC : 0 < S * C := mul_pos hS hC
  have eL0 : S * C * L0 = 2 * C * (S - C) + 2 * (1 + C + S - H) + C ^ 2 * H := by
    linear_combination C * hL0S + 2 * S * hxbC + (C - 2 * H + S + 2) * hCS
  have hLL : L0 ≤ L := le_of_mul_le_mul_left (by linarith) hSC
  -- the height is at least `3/2`, so both tilted squares fit between floor and ceiling
  have hH32 : 3 / 2 ≤ H := by
    by_contra hc; push Not at hc
    have : S * C * L0 < 4 * (S * C) := by nlinarith
    nlinarith [sq_nonneg (C - S), sq_nonneg (C + S - 1), mul_pos hC hS]
  have hk2 : 2 * k ≤ H := by nlinarith [sq_nonneg (C - S)]
  have hk1 : 1 ≤ 2 * k := by nlinarith
  -- `x_b ≥ k` and `x_c - k ≥ 1` (`x_c = L0 - x_b`)
  have F2 : k ≤ xb := by
    have : 0 ≤ C * (xb - k) := by
      nlinarith [sq_nonneg (C - S), mul_pos hC hS, mul_nonneg hS.le (by linarith : (0 : ℝ) ≤ 2 - H),
        mul_nonneg (mul_nonneg hS.le hS.le) (by nlinarith : (0 : ℝ) ≤ 1 - S)]
    exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hC).1 this)
  have F3 : 1 + k ≤ L0 - xb := by
    have g := core_g hC.le hS.le hCS
    have : 0 ≤ S * C * (L0 - xb - k - 1) := by
      have e : S * C * (L0 - xb - k - 1) = (S / 2 + C - S ^ 2 - 2 * C ^ 2 + (C + S) / 2 *
          (S ^ 2 - C * S + 2 * C ^ 2)) + (2 - H) := by
        linear_combination C * hL0S + S * hxbC + (2 - H) * hCS
      rw [e]; linarith
    have := (mul_nonneg_iff_of_pos_left hSC).1 this; linarith
  -- the angle
  set θ := Real.arccos C
  have hcos : Real.cos θ = C := Real.cos_arccos (by linarith) (by nlinarith)
  have hsin : Real.sin θ = S := by
    rw [Real.sin_arccos, show 1 - C ^ 2 = S ^ 2 by linarith]; exact Real.sqrt_sq hS.le
  have hkθ : (|Real.cos θ| + |Real.sin θ|) / 2 = k := by rw [hcos, hsin, abs_of_pos hC, abs_of_pos hS]
  refine RectPacks.mono ?_ hLL
  refine ⟨![(1 / 2, 1 / 2), (xb, H - k), (L0 - xb, k), (L0 - 1 / 2, H - 1 / 2)], ![0, θ, θ, 0], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sq_zero_subset (by norm_num) (by simp; linarith) (by norm_num) (by simp; linarith)
    · show sq (xb, H - k) θ 1 ⊆ rbox L0 H
      apply sq_subset_rbox <;> rw [hkθ] <;> simp only <;> linarith
    · show sq (L0 - xb, k) θ 1 ⊆ rbox L0 H
      apply sq_subset_rbox <;> rw [hkθ] <;> simp only <;> linarith
    · exact sq_zero_subset (by simp; linarith) (by simp) (by simp; linarith) (by simp)
  · -- interiors: each pair is split by a line
    have iA : ∀ p, p ∈ sqInt ((1 / 2, 1 / 2) : ℝ × ℝ) 0 1 → p.1 < 1 ∧ p.2 < 1 := by
      intro p hp; rw [sqInt_zero, abs_lt, abs_lt] at hp; simp only at hp; constructor <;> linarith
    have iD : ∀ p, p ∈ sqInt ((L0 - 1 / 2, H - 1 / 2) : ℝ × ℝ) 0 1 → L0 - 1 < p.1 ∧ H - 1 < p.2 := by
      intro p hp; rw [sqInt_zero, abs_lt, abs_lt] at hp; simp only at hp; constructor <;> linarith
    have iT : ∀ c p : ℝ × ℝ, p ∈ sqInt c θ 1 →
        -(1 / 2) < (p.1 - c.1) * C + (p.2 - c.2) * S ∧ (p.1 - c.1) * C + (p.2 - c.2) * S < 1 / 2 ∧
        -(1 / 2) < -(p.1 - c.1) * S + (p.2 - c.2) * C ∧ -(p.1 - c.1) * S + (p.2 - c.2) * C < 1 / 2 := by
      intro c p hp
      obtain ⟨h1, h2⟩ := hp
      simp only [coord, hcos, hsin] at h1 h2
      rw [abs_lt] at h1 h2
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    have dAB : Disjoint (sqInt ((1 / 2, 1 / 2) : ℝ × ℝ) 0 1) (sqInt (xb, H - k) θ 1) := by
      rw [Set.disjoint_left]; intro p h1 h2
      obtain ⟨a1, a2⟩ := iA p h1; obtain ⟨b1, -, -, -⟩ := iT _ p h2
      simp only at b1
      linarith [mul_lt_mul_of_pos_left a1 hC, mul_lt_mul_of_pos_left a2 hS]
    have dCD : Disjoint (sqInt (L0 - xb, k) θ 1) (sqInt ((L0 - 1 / 2, H - 1 / 2) : ℝ × ℝ) 0 1) := by
      rw [Set.disjoint_left]; intro p h1 h2
      obtain ⟨-, c2, -, -⟩ := iT _ p h1; obtain ⟨d1, d2⟩ := iD p h2
      simp only at c2
      linarith [mul_lt_mul_of_pos_left d1 hC, mul_lt_mul_of_pos_left d2 hS]
    have dBC : Disjoint (sqInt (xb, H - k) θ 1) (sqInt (L0 - xb, k) θ 1) := by
      rw [Set.disjoint_left]; intro p h1 h2
      obtain ⟨-, -, b3, -⟩ := iT _ p h1; obtain ⟨-, -, -, c4⟩ := iT _ p h2
      simp only at b3 c4
      linarith
    have dAC : Disjoint (sqInt ((1 / 2, 1 / 2) : ℝ × ℝ) 0 1) (sqInt (L0 - xb, k) θ 1) := by
      rw [Set.disjoint_left]; intro p h1 h2
      have h3 := (sqInt_x hcos hsin hC hS hCS h2).1; have h4 := (iA p h1).1
      simp only at h3; linarith
    have dBD : Disjoint (sqInt (xb, H - k) θ 1) (sqInt ((L0 - 1 / 2, H - 1 / 2) : ℝ × ℝ) 0 1) := by
      rw [Set.disjoint_left]; intro p h1 h2
      have h3 := (sqInt_x hcos hsin hC hS hCS h1).2; have h4 := (iD p h2).1
      simp only at h3; linarith
    have dAD : Disjoint (sqInt ((1 / 2, 1 / 2) : ℝ × ℝ) 0 1) (sqInt ((L0 - 1 / 2, H - 1 / 2) : ℝ × ℝ) 0 1) := by
      rw [Set.disjoint_left]; intro p h1 h2
      have := (iA p h1).1; have := (iD p h2).1; linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hij | exact dAB | exact dAB.symm | exact dAC | exact dAC.symm | exact dAD | exact dAD.symm | exact dBC | exact dBC.symm | exact dBD | exact dBD.symm | exact dCD | exact dCD.symm

/-- Four in a row. -/
theorem rect4_row {w h : ℝ} (hw : 4 ≤ w) (hh : 1 ≤ h) : RectPacks 4 w h := by
  apply upright_pack ![(1 / 2, 1 / 2), (3 / 2, 1 / 2), (5 / 2, 1 / 2), (7 / 2, 1 / 2)]
  · intro i; fin_cases i <;> exact sq_zero_subset (by norm_num) (by simp; linarith)
      (by norm_num) (by simp; linarith)
  · intro i j hij; left
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [abs_of_pos, abs_of_neg]

/-- A `2 × 2` block. -/
theorem rect4_block {w h : ℝ} (hw : 2 ≤ w) (hh : 2 ≤ h) : RectPacks 4 w h := by
  apply upright_pack ![(1 / 2, 1 / 2), (3 / 2, 1 / 2), (1 / 2, 3 / 2), (3 / 2, 3 / 2)]
  · intro i; fin_cases i <;> exact sq_zero_subset (by norm_num) (by simp; linarith)
      (by norm_num) (by simp; linarith)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [abs_of_pos, abs_of_neg]

/-- The tilted piece of `R₄`'s boundary: some unit `(C, S)`, `C, S > 0`, with `L ≥ L(t, H)`. -/
def Fried4 (L H : ℝ) : Prop :=
  ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ C ^ 2 + S ^ 2 = 1 ∧
    2 * C * (S - C) + 2 * (1 + C + S - H) + C ^ 2 * H ≤ S * C * L

/-- **`R₄` exactly.**  Four unit squares (any angles) fit in `[0,w] × [0,h]` iff both sides are at least
`1` and: both are at least `2`, or one is at least `4`, or the short side `s < 2` and the long side `ℓ`
satisfy `ℓ ≥ L(t, s)` for some `t ∈ (0°, 90°)` (`Fried4 ℓ s`; Friedman's piece of `S₃`, mostly Morandi). -/
theorem rect4_iff {w h : ℝ} : RectPacks 4 w h ↔ 1 ≤ w ∧ 1 ≤ h ∧
    ((2 ≤ w ∧ 2 ≤ h) ∨ 4 ≤ w ∨ 4 ≤ h ∨ (h < 2 ∧ Fried4 w h) ∨ (w < 2 ∧ Fried4 h w)) := by
  constructor
  · intro hp
    obtain ⟨hw, hh⟩ := one_le_sides (hp.choose_spec.choose_spec.1 0)
    refine ⟨hw, hh, ?_⟩
    rcases lt_or_ge h 2 with hh2 | hh2
    · rcases rect4_lower hp hh2 with h4 | h4
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh2, h4⟩)))
    rcases lt_or_ge w 2 with hw2 | hw2
    · rcases rect4_lower hp.swap hw2 with h4 | h4
      · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw2, h4⟩)))
    · exact Or.inl ⟨hw2, hh2⟩
  · rintro ⟨hw, hh, h2 | h4 | h4 | ⟨hh2, C, S, hC, hS, hCS, hF⟩ | ⟨hw2, C, S, hC, hS, hCS, hF⟩⟩
    · exact rect4_block h2.1 h2.2
    · exact rect4_row h4 hh
    · exact (rect4_row h4 hw).swap
    · rcases le_or_gt 4 w with h4 | h4
      · exact rect4_row h4 hh
      · exact rect4_friedman hC hS hCS hh2 hF h4
    · rcases le_or_gt 4 h with h4 | h4
      · exact (rect4_row h4 hw).swap
      · exact (rect4_friedman hC hS hCS hw2 hF h4).swap

end SquarePacking
