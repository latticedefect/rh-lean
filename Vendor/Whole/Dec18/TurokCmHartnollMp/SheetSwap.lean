import Vendor.Whole.Dec18.TurokCmHartnollMp.LadderSeam

/-!
# Turok's sheet swap is the Frobenius pair swap and a Hecke `T₂` edge

Boyle–Turok's two-sheeted universe (arXiv:2109.06204): the Friedmann equation `ȧ² = (r − 3κa² + λa⁴)/3` (their eq. 3),
the modulus `(1 + m)²/m = (3κ)²/(λr)` (eq. 6) with "either root" `m`, the duality `a ↦ 1/a`, `r ↔ λ` (eq. 4), and the
isometry `a ↦ −a` exchanging the two sheets (the half period of `sn`).

* **On the modulus.** The two roots `m`, `1/m` of eq. 6 are the Frobenius pair of `X² − (x − 2)X + 1` (`q = 1`), and `m`
  is the ratio `A₁/A₂` of the two turning points `A = a²` of the Friedmann quartic. The quartic's turning points are twice
  the horizons of the Kerr hole `M = 3κ/(4λ)`, `a = √(r/λ)/2`: close-to-flat `(3κ)² < 4λr` is the over-extremal hole,
  the Einstein static universe `(3κ)² = 4λr` the extremal one, far-from-flat the sub-extremal one; the duality (eq. 4)
  inverts the turning points and swaps `m ↔ 1/m`.
* **On the torus.** The time torus (`sn`'s curve) and its quotient by the sheet swap (Legendre's curve) satisfy the
  level-2 modular equation `Φ₂(j_time, j_quot) = 0` for every `m`: they are 2-isogenous, an edge of the Hecke
  correspondence `T₂`. At the corners: `Φ₂(1728, 1728) = 0` (the `T₂` self-loop at `j = 1728`) and `Φ₂(0, 0) ≠ 0`.
* **On the Brandt graph.** The Frobenius swap `frob167` commutes with `B = T₂`, fixes every CM cell, and its odd part is
  exactly the golden plane `span(g₁, g₂)`.
-/

namespace RH.SheetSwap

open RH.CMCorners

section Field

variable {K : Type*} [Field K]

/-! ## 1. The modulus: the Frobenius pair at `q = 1` -/

/-- The swap `m ↦ 1/m` fixes Turok's `x`. -/
theorem turokX_inv {m : K} (hm : m ≠ 0) : turokX (1 / m) = turokX m := by
  unfold turokX
  field_simp
  ring

/-- **Turok's eq. 6 is the Hecke quadratic at `q = 1`**: `m` and `1/m` are the two roots of `X² − (x − 2)X + 1`. -/
theorem turok_hecke {m : K} (hm : m ≠ 0) :
    m ^ 2 - (turokX m - 2) * m + 1 = 0 ∧ (1 / m) ^ 2 - (turokX m - 2) * (1 / m) + 1 = 0 := by
  unfold turokX
  constructor <;> field_simp <;> ring

/-- **Turok's modulus is the ratio of two roots**: if `A₁ + A₂ = s` and `A₁A₂ = p ≠ 0`, then `m = A₁/A₂` and its swap
`1/m = A₂/A₁` both have `x = s²/p`. -/
theorem turokX_ratio {s p A₁ A₂ : K} (h1 : A₁ + A₂ = s) (h2 : A₁ * A₂ = p) (hp : p ≠ 0) :
    turokX (A₁ / A₂) = s ^ 2 / p ∧ turokX (A₂ / A₁) = s ^ 2 / p := by
  have hA1 : A₁ ≠ 0 := by rintro rfl; simp at h2; exact hp h2.symm
  have hA2 : A₂ ≠ 0 := by rintro rfl; simp at h2; exact hp h2.symm
  subst h1 h2
  unfold turokX
  constructor
  · field_simp
    ring
  · field_simp

/-- Turok's Friedmann turning-point polynomial in `A = a²` (his eq. 3, `ȧ² = (r − 3κa² + λa⁴)/3`). -/
def turning (lam κ r A : K) : K := lam * A ^ 2 - 3 * κ * A + r

/-- Vieta for two distinct turning points. -/
theorem turning_vieta {lam κ r A₁ A₂ : K} (hl : lam ≠ 0) (hne : A₁ ≠ A₂)
    (h1 : turning lam κ r A₁ = 0) (h2 : turning lam κ r A₂ = 0) :
    A₁ + A₂ = 3 * κ / lam ∧ A₁ * A₂ = r / lam := by
  unfold turning at h1 h2
  have hs : (A₁ - A₂) * (lam * (A₁ + A₂) - 3 * κ) = 0 := by linear_combination h1 - h2
  have hsum : lam * (A₁ + A₂) = 3 * κ := by
    have := (mul_eq_zero.1 hs).resolve_left (sub_ne_zero.2 hne)
    linear_combination this
  constructor
  · field_simp
    linear_combination hsum
  · field_simp
    linear_combination A₁ * hsum - h1

/-- **Eq. 6 from eq. 3**: the ratio of the two turning points is Turok's modulus, `x = (3κ)²/(λr)`, and so is its swap. -/
theorem turok_eq6 {lam κ r A₁ A₂ : K} (hl : lam ≠ 0) (hr : r ≠ 0) (hne : A₁ ≠ A₂)
    (h1 : turning lam κ r A₁ = 0) (h2 : turning lam κ r A₂ = 0) :
    turokX (A₁ / A₂) = (3 * κ) ^ 2 / (lam * r) ∧ turokX (A₂ / A₁) = (3 * κ) ^ 2 / (lam * r) := by
  obtain ⟨hs, hp⟩ := turning_vieta hl hne h1 h2
  have hp0 : r / lam ≠ 0 := div_ne_zero hr hl
  have h := turokX_ratio hs hp hp0
  have he : (3 * κ / lam) ^ 2 / (r / lam) = (3 * κ) ^ 2 / (lam * r) := by
    field_simp
  rw [he] at h
  exact h

/-- **The duality (eq. 4)**: `a ↦ 1/a`, `r ↔ λ` sends the turning polynomial to its reciprocal. -/
theorem duality {lam κ r A : K} (hA : A ≠ 0) : turning lam κ r A = A ^ 2 * turning r κ lam (1 / A) := by
  unfold turning
  field_simp
  ring

/-! ## 2. The torus: the sheet-swap quotient is a `T₂` neighbour -/

/-- The classical modular polynomial of level 2. -/
def phi2 (X Y : K) : K :=
  X ^ 3 + Y ^ 3 - X ^ 2 * Y ^ 2 + 1488 * (X ^ 2 * Y + X * Y ^ 2) - 162000 * (X ^ 2 + Y ^ 2) +
    40773375 * X * Y + 8748000000 * (X + Y) - 157464000000000

/-- **The time torus and its sheet-swap quotient are 2-isogenous**: `Φ₂(j_time(x), j_quot(x)) = 0` for every `x ≠ 4`. -/
theorem sheet_quotient_isogenous {x : K} (hx : x ≠ 4) : phi2 (jSn x) (jTurok x) = 0 := by
  have h : x - 4 ≠ 0 := sub_ne_zero.2 hx
  unfold phi2 jSn jTurok
  field_simp
  ring

/-- **On the Weierstrass curves**: for `m ≠ 0, 1`, `Φ₂(j(sn's curve), j(Legendre's curve)) = 0`. -/
theorem curves_isogenous {m : K} (hm0 : m ≠ 0) (hm1 : m ≠ 1) [(snCurve m).IsElliptic]
    [(legendreCurve m).IsElliptic] : phi2 (snCurve m).j (legendreCurve m).j = 0 := by
  rw [snCurve_j, jSn_turokX hm0 hm1, legendreCurve_j, jLegendre_eq_jTurok hm0 hm1]
  apply sheet_quotient_isogenous
  intro h
  have h4 := turokX_sub_four hm0
  rw [h, sub_self] at h4
  have : (m - 1) ^ 2 = 0 := by
    have := h4.symm
    rw [div_eq_zero_iff] at this
    tauto
  exact hm1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

end Field

/-- **At the corners**: `Φ₂(1728, 1728) = 0` (the `T₂` self-loop at `j = 1728`), `Φ₂(0, 0) ≠ 0` (none at `j = 0`), and
`Φ₂(0, 54000) = 0`. -/
theorem corner_isogenies : phi2 (1728 : ℚ) 1728 = 0 ∧ phi2 (0 : ℚ) 0 ≠ 0 ∧ phi2 (0 : ℚ) 54000 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [phi2]

/-! ## 3. The real modulus: flatness is extremality -/

/-- The turning polynomial at `2ρ` is `4λ` times the Kerr horizon function of `M = 3κ/(4λ)`, `a = √(r/λ)/2`. -/
theorem turning_kerr {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) (ρ : ℝ) :
    turning lam κ r (2 * ρ) = 4 * lam * RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) ρ := by
  rw [RH.HeckeHoles.kerrDelta_hole (div_nonneg hr hl.le)]
  unfold turning
  field_simp

lemma scale_eqs (lam κ r : ℝ) (hl : 0 < lam) :
    (3 * κ / lam) ^ 2 = (3 * κ) ^ 2 / lam ^ 2 ∧ 4 * (r / lam) = (4 * lam * r) / lam ^ 2 := by
  have hl0 : lam ≠ 0 := hl.ne'
  refine ⟨div_pow _ _ _, ?_⟩
  field_simp

/-- **Close to flat is over-extremal**: `(3κ)² < 4λr` iff the hole has no real horizon. -/
theorem close_to_flat_iff {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) :
    (3 * κ) ^ 2 < 4 * lam * r ↔
      ∀ ρ : ℝ, RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) ρ ≠ 0 := by
  rw [RH.HeckeHoles.hole_no_horizon_iff (div_nonneg hr hl.le), (scale_eqs lam κ r hl).1, (scale_eqs lam κ r hl).2,
    div_lt_div_iff_of_pos_right (by positivity)]

/-- **The Einstein static universe is extremal**: `(3κ)² = 4λr` iff the horizon function is a perfect square. -/
theorem einstein_static_iff {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) :
    (3 * κ) ^ 2 = 4 * lam * r ↔
      ∃ r₀ : ℝ, ∀ ρ, RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) ρ = (ρ - r₀) ^ 2 := by
  rw [RH.HeckeHoles.hole_extremal_iff (div_nonneg hr hl.le), (scale_eqs lam κ r hl).1, (scale_eqs lam κ r hl).2,
    div_left_inj' (pow_ne_zero 2 hl.ne')]

/-- **Far from flat is sub-extremal**: `4λr < (3κ)²` iff the hole has two distinct real horizons (the recollapsing and
the bouncing universe). -/
theorem far_from_flat_iff {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) :
    4 * lam * r < (3 * κ) ^ 2 ↔
      ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) r₁ = 0 ∧
        RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) r₂ = 0 := by
  rw [RH.HeckeHoles.hole_two_horizons_iff (div_nonneg hr hl.le), (scale_eqs lam κ r hl).1, (scale_eqs lam κ r hl).2,
    div_lt_div_iff_of_pos_right (by positivity)]

/-! ## 4. The Brandt graph: the Frobenius swap -/

open RH.Connect.BrandtGolden

/-- **The Frobenius swap commutes with `T₂`**: `B (F i) (F j) = B i j`. -/
theorem frob_commutes_mat : brandt167.submatrix frob167 frob167 = brandt167 := by decide +kernel

theorem frob_commutes (i j : Fin 15) : brandt167 (frob167 i) (frob167 j) = brandt167 i j :=
  congrFun (congrFun frob_commutes_mat i) j

/-- The swap is an involution. -/
theorem frob_involution : frob167 * frob167 = 1 := by decide

/-- **The golden vectors are odd under the swap.** -/
theorem gold_odd : (∀ i, gold1 (frob167 i) = -gold1 i) ∧ ∀ i, gold2 (frob167 i) = -gold2 i := by
  constructor <;> decide

/-- **The odd part of the swap is exactly the golden plane**: `v ∘ F = −v` iff `v = c₁ g₁ + c₂ g₂`. -/
theorem odd_iff_golden (v : Fin 15 → ℚ) :
    swapVec v = -v ↔ ∃ c₁ c₂ : ℚ, v = fun i => c₁ * gold1 i + c₂ * gold2 i := by
  constructor
  · intro h
    have h' : ∀ i, v (frob167 i) = -v i := fun i => by simpa [swapVec] using congrFun h i
    refine ⟨v 4, v 7, ?_⟩
    have hF : ∀ i : Fin 15, i ≠ 4 → i ≠ 6 → i ≠ 7 → i ≠ 8 → frob167 i = i := by decide
    have h6 : frob167 4 = 6 := by decide
    have h8 : frob167 7 = 8 := by decide
    have z : ∀ i : Fin 15, i ≠ 4 → i ≠ 6 → i ≠ 7 → i ≠ 8 → v i = 0 := fun i a b c d => by
      have := h' i
      rw [hF i a b c d] at this
      linarith
    have e6 : v 6 = -v 4 := by
      have := h' 4
      rw [h6] at this
      exact this
    have e8 : v 8 = -v 7 := by
      have := h' 7
      rw [h8] at this
      exact this
    funext i
    fin_cases i <;> simp [gold1, gold2]
    all_goals first
      | exact z _ (by decide) (by decide) (by decide) (by decide)
      | linarith [e6, e8]
  · rintro ⟨c₁, c₂, rfl⟩
    funext i
    simp only [swapVec, Pi.neg_apply]
    rw [gold_odd.1 i, gold_odd.2 i]
    push_cast
    ring

/-- **The swap fixes every CM cell**, and the golden plane vanishes there. -/
theorem frob_fixes_cm : frob167 0 = 0 ∧ frob167 11 = 11 ∧ frob167 12 = 12 ∧ frob167 14 = 14 :=
  RH.BrandtCells.frob_cm

/-! ## 5. The seam -/

/-- **Turok's sheet swap, three ways.** On the modulus, `m ↔ 1/m` is the Frobenius pair of `X² − (x − 2)X + 1`; on the
real modulus, close-to-flat is the over-extremal hole; on the torus, the sheet-swap quotient is a `T₂` neighbour
(`Φ₂ = 0`), with a self-loop at `j = 1728` and none at `j = 0`; on the level-167 Brandt graph `T₂ = B` commutes with the
Frobenius swap, which fixes the CM cells and is odd exactly on the golden plane. -/
theorem sheet_swap_seam :
    (∀ m : ℂ, m ≠ 0 → turokX (1 / m) = turokX m ∧
        m ^ 2 - (turokX m - 2) * m + 1 = 0 ∧ (1 / m) ^ 2 - (turokX m - 2) * (1 / m) + 1 = 0) ∧
      (∀ lam κ r : ℝ, 0 < lam → 0 ≤ r → ((3 * κ) ^ 2 < 4 * lam * r ↔
        ∀ ρ : ℝ, RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) ρ ≠ 0)) ∧
      (∀ x : ℂ, x ≠ 4 → phi2 (jSn x) (jTurok x) = 0) ∧
      (phi2 (1728 : ℚ) 1728 = 0 ∧ phi2 (0 : ℚ) 0 ≠ 0) ∧
      ((∀ i j : Fin 15, brandt167 (frob167 i) (frob167 j) = brandt167 i j) ∧
        (frob167 0 = 0 ∧ frob167 11 = 11 ∧ frob167 12 = 12 ∧ frob167 14 = 14) ∧
        ∀ v : Fin 15 → ℚ, swapVec v = -v ↔ ∃ c₁ c₂ : ℚ, v = fun i => c₁ * gold1 i + c₂ * gold2 i) :=
  ⟨fun _ hm => ⟨turokX_inv hm, turok_hecke hm⟩, fun _ _ _ hl hr => close_to_flat_iff hl hr,
    fun _ hx => sheet_quotient_isogenous hx, ⟨corner_isogenies.1, corner_isogenies.2.1⟩,
    ⟨frob_commutes, frob_fixes_cm, odd_iff_golden⟩⟩

end RH.SheetSwap
