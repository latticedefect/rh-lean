-- VENDORED from intake/raw/plans_2026-11-07/kerr_complex_time/KerrComplexTime.lean@b64d42b5 (whole file, sealed as it is; source sha256 58aaaac747fd6f66b4421c07aad03d942e6ff54f0ada6429cbfb8255f88bac2a): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Theorems.Thm_RH_SheetSwap_sigma_apply
import Theorems.Thm_RH_SheetSwap_sigma_r5
import Theorems.Thm_RH_SheetSwap_r5_mul_self
import Definitions.Def_RH_Triangle_FoldOrbits
import Theorems.Thm_RH_Hammer_WeilCohnElkies_isWindow_comp_mul
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Theorems.Thm_RH_Stitch_B2_primeComb_eq_zero_of_le_two
import Theorems.Thm_RH_FoldOrbits_rh_of_rungDefinite
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_rh
import Theorems.Thm_RH_FoldOrbits_rungRefl_fixed_iff
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_gt_four
import Theorems.Thm_RH_FoldOrbits_not_rungDefinite_twelve_add
import Theorems.Thm_RH_FoldOrbits_zeta_ne_zero_of_re_nonpos
import Theorems.Thm_RH_Paths_Scattering_isPole_phi_iff
import Theorems.Thm_RH_Paths_Scattering_rh_iff_resonances_quarter

/-!
# KerrComplexTime: the two horizons as two fixed points, in complex time, and golden Kerr

Tom: "−k should be put in complex time, u and v the two fixed points", "formalize and try it" (after OpenAI's near-Kerr preprint,
`intake/raw/openai_near_kerr/`, §7.1: `Δ = (r − r₋)(r − r₊)`, `κ₋ = (r₊ − r₋)/(2(r₋² + a²))`, the lapse `q₀ e^{−κ(u+v)} A`).

Subextremal Kerr, `0 < a < M`: the horizons `r± = M ± √(M² − a²)` are the two roots of `Δ = r² − 2Mr + a²` (`delta_eq`), with
`r₊ + r₋ = 2M`, `r₊ r₋ = a²`, `r±² + a² = 2M r±`. The surface gravities `κ± = (r₊ − r₋)/(2(r±² + a²))` satisfy `κ₊ r₊ = κ₋ r₋` and
`κ₋/κ₊ = r₊/r₋` (`kappa_mul`, `kappa_ratio`). The tortoise derivative splits exactly over the two fixed points:
`(r² + a²)/Δ = 1 + (1/(2κ₊))/(r − r₊) − (1/(2κ₋))/(r − r₋)` (`tortoise_split`), so
`r* = r + (1/(2κ₊)) log|r − r₊| − (1/(2κ₋)) log|r − r₋|` (`tortoise_hasDerivAt`). In complex time `t = iτ` the boost
`(u, v) ↦ (e^{−κt}u, e^{κt}v)` (which fixes the horizons `u = 0`, `v = 0` and keeps `uv`, `boost_mul`) is the rotation `z ↦ e^{iκτ} z`,
periodic with period `2π/κ` (`rotation_periodic`), and the lapse `e^{−iκ(u+v)}` has modulus one (`wick_lapse_norm`).

Golden Kerr: spin `a = 2M/√5` gives `r± = M(1 ± 1/√5)` and `κ₋/κ₊ = φ²` (`golden_kerr`). Over `ℚ(√5)` the horizons are
`M(1 ± √5/5)`, and the sheet swap `σ : √5 ↦ −√5` of `RH.SheetSwap` exchanges them (`sheet_swap_horizons`).

Dimension (Tom: "what happends if we decrease dimenions or increase"): the law `κ₊ r₊ = κ₋ r₋` holds iff `r₊ r₋ = a²`
(`kappa_law_iff`); for Kerr–Newman `r₊ r₋ = a² + Q²`, so it holds iff `Q = 0`: the photon breaks it (`kerrNewman_kappa_law_iff`). Up in
dimension with one spin (Myers–Perry, `D ≥ 5`) `Δ_D` has at most one positive zero: no inner horizon, no second fixed point
(`myersPerry_at_most_one_horizon`). Down to `2 + 1` (BTZ, `Λ < 0`) the lapse factors over two horizons and the law holds as in Kerr
(`btz_two_horizons`).

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/kerr_complex_time/KerrComplexTime.lean`.
Checked with `lake env lean` at the pin: every theorem below depends on at most `[propext, Classical.choice, Quot.sound]`.
-/

namespace RH.KerrComplexTime

open Real

section Horizons

variable (M a : ℝ)

/-- `√(M² − a²)`. -/
noncomputable def D : ℝ := Real.sqrt (M ^ 2 - a ^ 2)
/-- The outer horizon `r₊ = M + √(M² − a²)`. -/
noncomputable def rp : ℝ := M + D M a
/-- The inner horizon `r₋ = M − √(M² − a²)`. -/
noncomputable def rm : ℝ := M - D M a
/-- The outer surface gravity `κ₊ = (r₊ − r₋)/(2(r₊² + a²))`. -/
noncomputable def kp : ℝ := (rp M a - rm M a) / (2 * (rp M a ^ 2 + a ^ 2))
/-- The inner surface gravity `κ₋ = (r₊ − r₋)/(2(r₋² + a²))`. -/
noncomputable def km : ℝ := (rp M a - rm M a) / (2 * (rm M a ^ 2 + a ^ 2))

variable {M a}

theorem D_sq (h : a ≤ M) (ha : 0 ≤ a) : D M a ^ 2 = M ^ 2 - a ^ 2 :=
  Real.sq_sqrt (by nlinarith)

theorem D_pos (h : a < M) (ha : 0 ≤ a) : 0 < D M a :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem D_lt (h : a < M) (ha : 0 < a) : D M a < M := by
  have h1 := D_sq h.le ha.le
  have h2 := D_pos h ha.le
  nlinarith

/-- `r₊ + r₋ = 2M`. -/
theorem rp_add_rm : rp M a + rm M a = 2 * M := by unfold rp rm; ring

/-- `r₊ r₋ = a²`. -/
theorem rp_mul_rm (h : a ≤ M) (ha : 0 ≤ a) : rp M a * rm M a = a ^ 2 := by
  unfold rp rm; have := D_sq h ha; nlinarith

/-- **The two fixed points**: `Δ = r² − 2Mr + a² = (r − r₋)(r − r₊)`. -/
theorem delta_eq (h : a ≤ M) (ha : 0 ≤ a) (r : ℝ) : r ^ 2 - 2 * M * r + a ^ 2 = (r - rm M a) * (r - rp M a) := by
  have := D_sq h ha; unfold rp rm; nlinarith

/-- `r₊² + a² = 2M r₊`. -/
theorem rp_sq_add (h : a ≤ M) (ha : 0 ≤ a) : rp M a ^ 2 + a ^ 2 = 2 * M * rp M a := by
  have := delta_eq h ha (rp M a); rw [sub_self, mul_zero] at this; linarith

/-- `r₋² + a² = 2M r₋`. -/
theorem rm_sq_add (h : a ≤ M) (ha : 0 ≤ a) : rm M a ^ 2 + a ^ 2 = 2 * M * rm M a := by
  have := delta_eq h ha (rm M a); rw [sub_self, zero_mul] at this; linarith

theorem rm_pos (h : a < M) (ha : 0 < a) : 0 < rm M a := by unfold rm; linarith [D_lt h ha]

theorem rp_gt_rm (h : a < M) (ha : 0 < a) : rm M a < rp M a := by unfold rp rm; linarith [D_pos h ha.le]

/-- **The surface gravities through the horizons**: `κ₊ r₊ = κ₋ r₋` (both `= (r₊ − r₋)/(4M)`). -/
theorem kappa_mul (h : a < M) (ha : 0 < a) : kp M a * rp M a = km M a * rm M a := by
  have hM : 0 < M := lt_trans ha h
  have h1 := rp_sq_add h.le ha.le
  have h2 := rm_sq_add h.le ha.le
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm (rp_gt_rm h ha)
  unfold kp km
  rw [h1, h2]
  field_simp

/-- **The blueshift beats the redshift**: `κ₋/κ₊ = r₊/r₋ > 1`. -/
theorem kappa_ratio (h : a < M) (ha : 0 < a) : km M a / kp M a = rp M a / rm M a := by
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm (rp_gt_rm h ha)
  have hkp : 0 < kp M a := by
    unfold kp; have := rp_gt_rm h ha
    exact div_pos (by linarith) (by positivity)
  have := kappa_mul h ha
  rw [div_eq_div_iff hkp.ne' hrm.ne']; linarith

/-- **The tortoise derivative splits over the two fixed points**:
`(r² + a²)/((r − r₋)(r − r₊)) = 1 + (1/(2κ₊))/(r − r₊) − (1/(2κ₋))/(r − r₋)`. -/
theorem tortoise_split (h : a < M) (ha : 0 < a) {r : ℝ} (h1 : r ≠ rp M a) (h2 : r ≠ rm M a) :
    (r ^ 2 + a ^ 2) / ((r - rm M a) * (r - rp M a))
      = 1 + (1 / (2 * kp M a)) / (r - rp M a) - (1 / (2 * km M a)) / (r - rm M a) := by
  have hd := rp_gt_rm h ha
  have hsp := rp_sq_add h.le ha.le
  have hsm := rm_sq_add h.le ha.le
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm hd
  have hM : 0 < M := lt_trans ha h
  have e1 : r - rp M a ≠ 0 := sub_ne_zero.mpr h1
  have e2 : r - rm M a ≠ 0 := sub_ne_zero.mpr h2
  have ep : 1 / (2 * kp M a) = (rp M a ^ 2 + a ^ 2) / (rp M a - rm M a) := by
    unfold kp; field_simp [show rp M a - rm M a ≠ 0 by linarith]
  have em : 1 / (2 * km M a) = (rm M a ^ 2 + a ^ 2) / (rp M a - rm M a) := by
    unfold km; field_simp [show rp M a - rm M a ≠ 0 by linarith]
  rw [ep, em]
  have hsum := rp_add_rm (M := M) (a := a)
  have hprod := rp_mul_rm h.le ha.le
  field_simp [show rp M a - rm M a ≠ 0 by linarith]
  nlinarith [hsum, hprod]

/-- **The tortoise coordinate**: `r* = r + (1/(2κ₊)) log|r − r₊| − (1/(2κ₋)) log|r − r₋|` has derivative `(r² + a²)/Δ` off the horizons
(`Real.log` is `log |·|`). -/
theorem tortoise_hasDerivAt (h : a < M) (ha : 0 < a) {r : ℝ} (h1 : r ≠ rp M a) (h2 : r ≠ rm M a) :
    HasDerivAt (fun r => r + (1 / (2 * kp M a)) * Real.log (r - rp M a) - (1 / (2 * km M a)) * Real.log (r - rm M a))
      ((r ^ 2 + a ^ 2) / ((r - rm M a) * (r - rp M a))) r := by
  rw [tortoise_split h ha h1 h2]
  have e1 : r - rp M a ≠ 0 := sub_ne_zero.mpr h1
  have e2 : r - rm M a ≠ 0 := sub_ne_zero.mpr h2
  have d1 := ((hasDerivAt_id r).sub_const (rp M a)).log e1
  have d2 := ((hasDerivAt_id r).sub_const (rm M a)).log e2
  have := ((hasDerivAt_id r).add (d1.const_mul (1 / (2 * kp M a)))).sub (d2.const_mul (1 / (2 * km M a)))
  exact this.congr_deriv (by simp only [id, mul_one_div])

end Horizons

section ComplexTime

/-- **The boost keeps `uv`**: `(e^{−κt}u)(e^{κt}v) = uv`; its fixed lines are the horizons `u = 0`, `v = 0`. -/
theorem boost_mul (κ t u v : ℝ) : (Real.exp (-κ * t) * u) * (Real.exp (κ * t) * v) = u * v := by
  have : Real.exp (-κ * t) * Real.exp (κ * t) = 1 := by rw [← Real.exp_add]; simp
  calc (Real.exp (-κ * t) * u) * (Real.exp (κ * t) * v) = (Real.exp (-κ * t) * Real.exp (κ * t)) * (u * v) := by ring
    _ = u * v := by rw [this, one_mul]

/-- **In complex time the boost is a rotation of period `2π/κ`**: `e^{iκ(τ + 2π/κ)} = e^{iκτ}`. -/
theorem rotation_periodic (κ τ : ℝ) (hκ : κ ≠ 0) :
    Complex.exp (Complex.I * κ * (τ + 2 * π / κ)) = Complex.exp (Complex.I * κ * τ) := by
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have : Complex.I * κ * (τ + 2 * π / κ) = Complex.I * κ * τ + 2 * π * Complex.I := by
    field_simp
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **The Wick-rotated lapse has modulus one**: `|e^{−iκ(u+v)}| = 1` for real `κ, u, v`: the blueshift becomes a phase. -/
theorem wick_lapse_norm (κ u v : ℝ) : ‖Complex.exp (-(Complex.I * κ) * (u + v))‖ = 1 := by
  rw [show -(Complex.I * κ) * ((u : ℂ) + v) = ((-(κ * (u + v)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

end ComplexTime

section Golden

/-- **Golden Kerr**: at spin `a = 2M/√5` the horizons are `r± = M(1 ± 1/√5)` and `κ₋/κ₊ = φ²`. -/
theorem golden_kerr {M : ℝ} (hM : 0 < M) :
    rp M (2 * M / Real.sqrt 5) = M * (1 + 1 / Real.sqrt 5) ∧ rm M (2 * M / Real.sqrt 5) = M * (1 - 1 / Real.sqrt 5) ∧
      2 * M / Real.sqrt 5 < M ∧
      km M (2 * M / Real.sqrt 5) / kp M (2 * M / Real.sqrt 5) = Real.goldenRatio ^ 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := by positivity
  have h5g : 2 < Real.sqrt 5 := by rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                                   exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set a := 2 * M / Real.sqrt 5 with hadef
  have ha : 0 < a := by positivity
  have hlt : a < M := by rw [hadef, div_lt_iff₀ h5p]; nlinarith
  have hD : D M a = M / Real.sqrt 5 := by
    unfold D
    rw [show M ^ 2 - a ^ 2 = (M / Real.sqrt 5) ^ 2 by rw [hadef]; field_simp; nlinarith]
    exact Real.sqrt_sq (by positivity)
  have hrp : rp M a = M * (1 + 1 / Real.sqrt 5) := by unfold rp; rw [hD]; ring
  have hrm : rm M a = M * (1 - 1 / Real.sqrt 5) := by unfold rm; rw [hD]; ring
  refine ⟨hrp, hrm, hlt, ?_⟩
  rw [kappa_ratio hlt ha, hrp, hrm, Real.goldenRatio]
  have h5' : (1:ℝ) - 1 / Real.sqrt 5 ≠ 0 := by
    have : 1 / Real.sqrt 5 < 1 := by rw [div_lt_one h5p]; linarith
    linarith
  rw [div_eq_iff (mul_ne_zero hM.ne' h5')]
  field_simp
  nlinarith [h5]

/-- **The sheet swap exchanges the two horizons of golden Kerr**: over `ℚ(√5)`, `σ(M(1 + √5/5)) = M(1 − √5/5)` (`√5/5 = 1/√5`). -/
theorem sheet_swap_horizons (M : ℚ) :
    RH.SheetSwap.sigma ((M : RH.SheetSwap.K5) * (1 + RH.SheetSwap.r5 / 5))
      = (M : RH.SheetSwap.K5) * (1 - RH.SheetSwap.r5 / 5) := by
  rw [map_mul, map_add, map_div₀, RH.SheetSwap.sigma_r5, map_one, map_ofNat, map_ratCast]
  ring

end Golden

section Dimension

/-- **The surface-gravity law needs `r₊ r₋ = a²`**: for two distinct horizons, `κ₊ r₊ = κ₋ r₋` (with `κ± = (r₊ − r₋)/(2(r±² + a²))`)
holds iff `r₊ r₋ = a²`; the difference is `(r₊ − r₋)(a² − r₊ r₋)`. -/
theorem kappa_law_iff {rp rm a : ℝ} (hne : rp ≠ rm) (hp : 0 < rp ^ 2 + a ^ 2) (hm : 0 < rm ^ 2 + a ^ 2) :
    (rp - rm) / (2 * (rp ^ 2 + a ^ 2)) * rp = (rp - rm) / (2 * (rm ^ 2 + a ^ 2)) * rm ↔ rp * rm = a ^ 2 := by
  have hd : rp - rm ≠ 0 := sub_ne_zero.mpr hne
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have : (rp - rm) * ((rp - rm) * (a ^ 2 - rp * rm)) = 0 := by nlinarith [h]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hd
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hd
      · linarith
  · intro h
    have : a ^ 2 = rp * rm := h.symm
    rw [this]; ring

/-- **Kerr–Newman: the photon breaks the law.** With horizons `r± = M ± √(M² − a² − Q²)` (so `r₊ r₋ = a² + Q²`), and `M² > a² + Q²`,
`κ₊ r₊ = κ₋ r₋` iff `Q = 0`. -/
theorem kerrNewman_kappa_law_iff {M a Q : ℝ} (ha : 0 < a) (hsub : a ^ 2 + Q ^ 2 < M ^ 2) :
    let D := Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)
    (((M + D) - (M - D)) / (2 * ((M + D) ^ 2 + a ^ 2)) * (M + D)
      = ((M + D) - (M - D)) / (2 * ((M - D) ^ 2 + a ^ 2)) * (M - D)) ↔ Q = 0 := by
  intro D
  have hD2 : D ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 := Real.sq_sqrt (by linarith)
  have hDp : 0 < D := Real.sqrt_pos.mpr (by linarith)
  have hne : M + D ≠ M - D := by intro h; linarith
  have hp : 0 < (M + D) ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (M + D), mul_pos ha ha]
  have hm : 0 < (M - D) ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (M - D), mul_pos ha ha]
  rw [kappa_law_iff hne hp hm]
  have hprod : (M + D) * (M - D) = a ^ 2 + Q ^ 2 := by nlinarith
  rw [hprod]
  constructor
  · intro h; have : Q ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  · intro h; rw [h]; ring

/-- **Higher dimensions, one spin: no second fixed point.** For Myers–Perry with a single spin in `D = n + 5 ≥ 5` dimensions,
`Δ_D(r) = r² + a² − μ/rⁿ` has at most one positive zero (`rⁿ(r² + a²)` is strictly increasing on `r > 0`): no inner horizon. -/
theorem myersPerry_at_most_one_horizon (n : ℕ) {μ a : ℝ} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (e₁ : r₁ ^ 2 + a ^ 2 - μ / r₁ ^ n = 0) (e₂ : r₂ ^ 2 + a ^ 2 - μ / r₂ ^ n = 0) : r₁ = r₂ := by
  have k₁ : r₁ ^ n * (r₁ ^ 2 + a ^ 2) = μ := by
    have hp : r₁ ^ n ≠ 0 := pow_ne_zero _ h₁.ne'
    field_simp at e₁; linarith
  have k₂ : r₂ ^ n * (r₂ ^ 2 + a ^ 2) = μ := by
    have hp : r₂ ^ n ≠ 0 := pow_ne_zero _ h₂.ne'
    field_simp at e₂; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have a1 : r₁ ^ n ≤ r₂ ^ n := pow_le_pow_left₀ h₁.le h.le n
    have a2 : r₁ ^ 2 + a ^ 2 < r₂ ^ 2 + a ^ 2 := by nlinarith
    have : r₁ ^ n * (r₁ ^ 2 + a ^ 2) < r₂ ^ n * (r₂ ^ 2 + a ^ 2) :=
      mul_lt_mul' a1 a2 (by positivity) (by positivity)
    linarith
  · have a1 : r₂ ^ n ≤ r₁ ^ n := pow_le_pow_left₀ h₂.le h.le n
    have a2 : r₂ ^ 2 + a ^ 2 < r₁ ^ 2 + a ^ 2 := by nlinarith
    have : r₂ ^ n * (r₂ ^ 2 + a ^ 2) < r₁ ^ n * (r₁ ^ 2 + a ^ 2) :=
      mul_lt_mul' a1 a2 (by positivity) (by positivity)
    linarith

/-- **Lower dimension: BTZ keeps two fixed points.** In `2 + 1` dimensions with `Λ = −1/ℓ²`, for horizons `0 < r₋ < r₊` with
`r₊² + r₋² = Mℓ²` and `r₊ r₋ = Jℓ/2`, the lapse is `r²/ℓ² − M + J²/(4r²) = (r² − r₊²)(r² − r₋²)/(ℓ² r²)`, and with
`κ± = (r₊² − r₋²)/(ℓ² r±)` the law `κ₊ r₊ = κ₋ r₋` holds as in Kerr. -/
theorem btz_two_horizons {ℓ M J rp rm r : ℝ} (hℓ : 0 < ℓ) (hr : r ≠ 0) (hM : rp ^ 2 + rm ^ 2 = M * ℓ ^ 2)
    (hJ : rp * rm = J * ℓ / 2) (hp : 0 < rp) (hm : 0 < rm) :
    r ^ 2 / ℓ ^ 2 - M + J ^ 2 / (4 * r ^ 2) = (r ^ 2 - rp ^ 2) * (r ^ 2 - rm ^ 2) / (ℓ ^ 2 * r ^ 2) ∧
      (rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rp) * rp = (rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rm) * rm := by
  have hJ' : J = 2 * rp * rm / ℓ := by field_simp; linarith
  have hM' : M = (rp ^ 2 + rm ^ 2) / ℓ ^ 2 := by field_simp; linarith
  constructor
  · rw [hJ', hM']; field_simp; ring
  · field_simp

end Dimension

section FoldKerr

/-- **Every fold rung is a Kerr black hole.** The rung `D` has zero lines `Re w = ½` and `Re w = spinAxis D = (D − 1)/2`
(`rungM D w = ζ(w) ζ(w − D/2 + 1)`), and `rungRefl D w = D/2 − w` exchanges them: the reflection about `D/4`, as `r ↦ 2M − r` exchanges
the horizons. With `M = D/4`, `a = √(D − 1)/2` and `D > 2`, the Kerr horizons are `r₋ = ½` and `r₊ = spinAxis D`. -/
theorem foldKerr_horizons {D : ℝ} (hD : 2 < D) :
    rp (D / 4) (Real.sqrt (D - 1) / 2) = RH.FoldOrbits.spinAxis D ∧ rm (D / 4) (Real.sqrt (D - 1) / 2) = 1 / 2 := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hD' : RH.KerrComplexTime.D (D / 4) (Real.sqrt (D - 1) / 2) = (D - 2) / 4 := by
    unfold RH.KerrComplexTime.D
    rw [show (D / 4) ^ 2 - (Real.sqrt (D - 1) / 2) ^ 2 = ((D - 2) / 4) ^ 2 by simp only [div_pow, hs]; ring]
    exact Real.sqrt_sq (by linarith)
  unfold rp rm RH.FoldOrbits.spinAxis
  rw [hD']; constructor <;> ring

/-- The rung reflection exchanges the two lines: `rungRefl D ½ = spinAxis D` and `rungRefl D (spinAxis D) = ½`. -/
theorem foldKerr_reflect (D : ℝ) :
    RH.FoldOrbits.rungRefl D (1 / 2) = (RH.FoldOrbits.spinAxis D : ℂ) ∧
      RH.FoldOrbits.rungRefl D (RH.FoldOrbits.spinAxis D) = 1 / 2 := by
  unfold RH.FoldOrbits.rungRefl RH.FoldOrbits.spinAxis
  constructor <;> push_cast <;> ring

/-- **The rung's surface-gravity ratio is `D − 1`**: `κ₋/κ₊ = r₊/r₋ = D − 1` for the Kerr black hole of rung `D > 2`. -/
theorem foldKerr_ratio {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) / kp (D / 4) (Real.sqrt (D - 1) / 2) = D - 1 := by
  have ha : 0 < Real.sqrt (D - 1) / 2 := by have := Real.sqrt_pos.mpr (show (0:ℝ) < D - 1 by linarith); linarith
  have hlt : Real.sqrt (D - 1) / 2 < D / 4 := by
    have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt (D - 1) - 2), Real.sqrt_nonneg (D - 1)]
  obtain ⟨h1, h2⟩ := foldKerr_horizons hD
  rw [kappa_ratio hlt ha, h1, h2]; unfold RH.FoldOrbits.spinAxis; ring

/-- **The even-lattice rungs `D = 8, 16, 24, 32`**: surface-gravity ratios `7, 15, 23, 31` and horizon gaps `r₊ − r₋ = 3, 7, 11, 15`. -/
theorem foldKerr_lattice_rungs :
    ((8:ℝ) - 1 = 7 ∧ (16:ℝ) - 1 = 15 ∧ (24:ℝ) - 1 = 23 ∧ (32:ℝ) - 1 = 31) ∧
      (RH.FoldOrbits.spinAxis 8 - 1 / 2 = 3 ∧ RH.FoldOrbits.spinAxis 16 - 1 / 2 = 7 ∧
        RH.FoldOrbits.spinAxis 24 - 1 / 2 = 11 ∧ RH.FoldOrbits.spinAxis 32 - 1 / 2 = 15) := by
  unfold RH.FoldOrbits.spinAxis; norm_num

/-- **The golden rungs**: the rung's ratio is `φ²` iff `D² − 5D + 5 = 0` (for `D > 2`, `D = (5 + √5)/2`; its Galois conjugate
`(5 − √5)/2` is the same equation's other root). -/
theorem foldKerr_golden {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) / kp (D / 4) (Real.sqrt (D - 1) / 2) = Real.goldenRatio ^ 2 ↔ D ^ 2 - 5 * D + 5 = 0 := by
  rw [foldKerr_ratio hD, Real.goldenRatio]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := by positivity
  constructor
  · intro h
    have hD1 : D = 1 + ((1 + Real.sqrt 5) / 2) ^ 2 := by linarith
    rw [hD1]; nlinarith [h5]
  · intro h
    have hq : (D - (5 + Real.sqrt 5) / 2) * (D - (5 - Real.sqrt 5) / 2) = 0 := by nlinarith [h5]
    rcases mul_eq_zero.mp hq with h1 | h1
    · have : D = (5 + Real.sqrt 5) / 2 := by linarith
      rw [this]; nlinarith [h5]
    · have hs3 : Real.sqrt 5 > 1 := by nlinarith
      have : D = (5 - Real.sqrt 5) / 2 := by linarith
      exfalso; have : D < 2 := by rw [this]; linarith
      linarith

/-- **The rung's surface gravities**: `κ₋ = (D − 2)/D` and `κ₊ = (D − 2)/(D(D − 1))` for the Kerr black hole of rung `D > 2`. At the photon
rung `D = 4`, `κ₋ = ½`: the rate of the pole weight `cosh(t/2)`. Compressing to `D → 2` (extremal, `r₊ → r₋`) sends both to `0`. -/
theorem foldKerr_kappa {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) = (D - 2) / D ∧ kp (D / 4) (Real.sqrt (D - 1) / 2) = (D - 2) / (D * (D - 1)) := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  obtain ⟨h1, h2⟩ := foldKerr_horizons hD
  unfold km kp
  rw [h1, h2]
  simp only [div_pow, hs]
  unfold RH.FoldOrbits.spinAxis
  have hD0 : D ≠ 0 := by linarith
  have hD1 : D - 1 ≠ 0 := by linarith
  have e1 : (2:ℝ) * (1 ^ 2 / 2 ^ 2 + (D - 1) / 2 ^ 2) = D / 2 := by ring
  have e2 : (2:ℝ) * (((D - 1) / 2) ^ 2 + (D - 1) / 2 ^ 2) = D * (D - 1) / 2 := by ring
  constructor
  · rw [e1, div_div_eq_mul_div]; field_simp; ring
  · rw [e2, div_div_eq_mul_div]; field_simp; ring

/-- At the photon rung `D = 4`: `κ₋ = ½`, `κ₊ = 1/6`. -/
theorem foldKerr_photon_rung :
    km (4 / 4) (Real.sqrt (4 - 1) / 2) = 1 / 2 ∧ kp (4 / 4) (Real.sqrt (4 - 1) / 2) = 1 / 6 := by
  obtain ⟨h1, h2⟩ := foldKerr_kappa (D := 4) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num

end FoldKerr

section ComplexSurfaceGravity

variable (M a : ℝ)

/-- The outer horizon angular velocity `Ω₊ = a/(r₊² + a²)`. -/
noncomputable def omp : ℝ := a / (rp M a ^ 2 + a ^ 2)
/-- The inner horizon angular velocity `Ω₋ = a/(r₋² + a²)`. -/
noncomputable def omm : ℝ := a / (rm M a ^ 2 + a ^ 2)

variable {M a}

/-- **`κ² + Ω² = 1/(4r²)` at each horizon**: `κ₊² + Ω₊² = 1/(4r₊²)`, `κ₋² + Ω₋² = 1/(4r₋²)`. -/
theorem kappa_sq_add_omega_sq (h : a < M) (ha : 0 < a) :
    kp M a ^ 2 + omp M a ^ 2 = 1 / (4 * rp M a ^ 2) ∧ km M a ^ 2 + omm M a ^ 2 = 1 / (4 * rm M a ^ 2) := by
  have hM : 0 < M := lt_trans ha h
  have h1 := rp_sq_add h.le ha.le
  have h2 := rm_sq_add h.le ha.le
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm (rp_gt_rm h ha)
  have hD := D_sq h.le ha.le
  have hgap : (rp M a - rm M a) ^ 2 / 4 + a ^ 2 = M ^ 2 := by unfold rp rm; nlinarith [hD]
  unfold kp km omp omm
  rw [h1, h2]
  constructor
  · rw [div_pow, div_pow]
    field_simp
    nlinarith [hgap]
  · rw [div_pow, div_pow]
    field_simp
    nlinarith [hgap]

/-- **The same angle at both horizons**: `Ω₊/κ₊ = Ω₋/κ₋ = 2a/(r₊ − r₋)`. -/
theorem omega_div_kappa (h : a < M) (ha : 0 < a) :
    omp M a / kp M a = 2 * a / (rp M a - rm M a) ∧ omm M a / km M a = 2 * a / (rp M a - rm M a) := by
  have hrm := rm_pos h ha
  have hgt := rp_gt_rm h ha
  have hrp : 0 < rp M a := lt_trans hrm hgt
  have hd : rp M a - rm M a ≠ 0 := by linarith
  have hp : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hm : rm M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold omp omm kp km
  constructor <;> field_simp

/-- **The complex surface gravity**: `(κ± + iΩ±) · 2r± = (√(M² − a²) + i a)/M` at both horizons, and that number has modulus one:
`κ± + iΩ± = e^{iθ}/(2r±)` with `sin θ = a/M`. -/
theorem complex_surface_gravity (h : a < M) (ha : 0 < a) :
    ((kp M a : ℂ) + Complex.I * omp M a) * (2 * rp M a) = ((D M a : ℂ) + Complex.I * a) / M ∧
      ((km M a : ℂ) + Complex.I * omm M a) * (2 * rm M a) = ((D M a : ℂ) + Complex.I * a) / M ∧
        ‖((D M a : ℂ) + Complex.I * a) / M‖ = 1 := by
  have hM : 0 < M := lt_trans ha h
  have h1 := rp_sq_add h.le ha.le
  have h2 := rm_sq_add h.le ha.le
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm (rp_gt_rm h ha)
  have hDsq := D_sq h.le ha.le
  have hDp := D_pos h ha.le
  have hgap : rp M a - rm M a = 2 * D M a := by unfold rp rm; ring
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hrpc : (rp M a : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
  have hrmc : (rm M a : ℂ) ≠ 0 := by exact_mod_cast hrm.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold kp omp; rw [h1, hgap]; push_cast; field_simp
  · unfold km omm; rw [h2, hgap]; push_cast; field_simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, div_eq_one_iff_eq hM.ne']
    rw [show (D M a : ℂ) + Complex.I * a = ⟨D M a, a⟩ by apply Complex.ext <;> simp]
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only
    rw [hDsq, show M ^ 2 - a ^ 2 + a ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM.le]

/-- **In rung units the inner horizon's complex surface gravity is a pure phase**: for the Kerr black hole of fold rung `D > 2`,
`κ₋² + Ω₋² = 1` (`r₋ = ½`), and the phase is `((√(D − 1) + i)/√D)²`, i.e. `((D − 2) + 2i√(D − 1))/D`. -/
theorem foldKerr_phase {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) ^ 2 + omm (D / 4) (Real.sqrt (D - 1) / 2) ^ 2 = 1 ∧
      ((RH.KerrComplexTime.D (D / 4) (Real.sqrt (D - 1) / 2) : ℂ) + Complex.I * (Real.sqrt (D - 1) / 2 : ℝ)) / ((D / 4 : ℝ) : ℂ)
        = ((Real.sqrt (D - 1) : ℂ) + Complex.I) ^ 2 / D := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have ha : 0 < Real.sqrt (D - 1) / 2 := by have := Real.sqrt_pos.mpr (show (0:ℝ) < D - 1 by linarith); linarith
  have hlt : Real.sqrt (D - 1) / 2 < D / 4 := by
    nlinarith [sq_nonneg (Real.sqrt (D - 1) - 2), Real.sqrt_nonneg (D - 1)]
  obtain ⟨-, h2⟩ := kappa_sq_add_omega_sq hlt ha
  obtain ⟨-, hrm⟩ := foldKerr_horizons hD
  have hDK : RH.KerrComplexTime.D (D / 4) (Real.sqrt (D - 1) / 2) = (D - 2) / 4 := by
    unfold RH.KerrComplexTime.D
    rw [show (D / 4) ^ 2 - (Real.sqrt (D - 1) / 2) ^ 2 = ((D - 2) / 4) ^ 2 by simp only [div_pow, hs]; ring]
    exact Real.sqrt_sq (by linarith)
  refine ⟨?_, ?_⟩
  · rw [h2, hrm]; norm_num
  · rw [hDK]
    have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by linarith)
    have hsC : (Real.sqrt (D - 1) : ℂ) ^ 2 = (D : ℂ) - 1 := by exact_mod_cast hs
    have e : ((Real.sqrt (D - 1) : ℂ) + Complex.I) ^ 2 = (D : ℂ) - 2 + 2 * Complex.I * (Real.sqrt (D - 1) : ℂ) := by
      rw [add_sq, hsC, Complex.I_sq]; ring
    rw [e]
    push_cast
    field_simp
    ring

/-- **Golden Kerr's phase is the Gaussian prime of norm five**: at `a = 2M/√5`, `(√(M² − a²) + i a)/M = (1 + 2i)/√5`. -/
theorem golden_phase {M : ℝ} (hM : 0 < M) :
    ((D M (2 * M / Real.sqrt 5) : ℂ) + Complex.I * (2 * M / Real.sqrt 5 : ℝ)) / M = (1 + 2 * Complex.I) / (Real.sqrt 5 : ℂ) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := by positivity
  have hD : D M (2 * M / Real.sqrt 5) = M / Real.sqrt 5 := by
    unfold D
    rw [show M ^ 2 - (2 * M / Real.sqrt 5) ^ 2 = (M / Real.sqrt 5) ^ 2 by field_simp; nlinarith]
    exact Real.sqrt_sq (by positivity)
  rw [hD]
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h5c : (Real.sqrt 5 : ℂ) ≠ 0 := by exact_mod_cast h5p.ne'
  push_cast
  field_simp

end ComplexSurfaceGravity

section PositiveForm

/-- **The papers' positive form has reciprocal eigenvalues, golden at `s = ¼`.** For a unit timelike `U` with `s ≥ 0`, the form
`g + 2U♭⊗U♭` has eigenvalues `(√(1+s) ± √s)²` (C¹ paper, Lemma 3.1); they multiply to one, and at `s = ¼` they are `φ²` and `φ⁻²`. -/
theorem positive_form_golden {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt (1 + s) + Real.sqrt s) ^ 2 * (Real.sqrt (1 + s) - Real.sqrt s) ^ 2 = 1 ∧
      (Real.sqrt (1 + 1 / 4) + Real.sqrt (1 / 4)) ^ 2 = Real.goldenRatio ^ 2 ∧
      (Real.sqrt (1 + 1 / 4) - Real.sqrt (1 / 4)) ^ 2 = Real.goldenRatio⁻¹ ^ 2 := by
  have h1 : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5 : Real.sqrt (1 + 1 / 4 : ℝ) = Real.sqrt 5 / 2 := by
    rw [show (1 + 1 / 4 : ℝ) = 5 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_pow, show (Real.sqrt (1 + s) + Real.sqrt s) * (Real.sqrt (1 + s) - Real.sqrt s)
      = Real.sqrt (1 + s) ^ 2 - Real.sqrt s ^ 2 by ring, h1, h2]; ring
  · rw [h5, hq, Real.goldenRatio]; ring
  · rw [h5, hq, Real.inv_goldenRatio, Real.goldenConj]; ring

end PositiveForm

section Ergospheres

/-- **The two ergosurfaces are mirror images about `M`**: `r_E± (θ) = M ± √(M² − a² cos²θ)` add to `2M` (the flip `r ↦ 2M − r` swaps them,
as it swaps the horizons), and at the poles they are the horizons: `r_E± (0) = r±`. -/
theorem ergo_mirror (M a θ : ℝ) :
    (M + Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)) + (M - Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)) = 2 * M ∧
      M + Real.sqrt (M ^ 2 - a ^ 2 * Real.cos 0 ^ 2) = rp M a ∧ M - Real.sqrt (M ^ 2 - a ^ 2 * Real.cos 0 ^ 2) = rm M a := by
  refine ⟨by ring, ?_, ?_⟩ <;> simp [rp, rm, D]

/-- **The ergospheres touch at an imaginary angle**: with `y = ½ log(r₊/r₋)`, `a cosh y = M`, so at `θ = i y` the two ergosurfaces coincide:
`M² − a² cos²(iy) = 0`. -/
theorem ergo_touch {M a : ℝ} (h : a < M) (ha : 0 < a) :
    a * Real.cosh (Real.log (rp M a / rm M a) / 2) = M ∧
      ((M : ℂ) ^ 2 - (a : ℂ) ^ 2 * Complex.cos (Complex.I * (Real.log (rp M a / rm M a) / 2 : ℝ)) ^ 2 = 0) := by
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm (rp_gt_rm h ha)
  have hprod := rp_mul_rm h.le ha.le
  have hsum := rp_add_rm (M := M) (a := a)
  have ht : 0 < rp M a / rm M a := div_pos hrp hrm
  set y := Real.log (rp M a / rm M a) / 2 with hydef
  have hE2 : Real.exp y ^ 2 = (a / rm M a) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ) * y = Real.log (rp M a / rm M a) by rw [hydef]; push_cast; ring,
      Real.exp_log ht, div_pow, ← hprod]
    field_simp
  have hE : Real.exp y = a / rm M a :=
    (pow_left_inj₀ (Real.exp_pos y).le (div_pos ha hrm).le two_ne_zero).mp hE2
  have key : a * Real.cosh y = M := by
    rw [Real.cosh_eq, Real.exp_neg, hE]
    field_simp
    nlinarith [hprod, hsum]
  refine ⟨key, ?_⟩
  rw [mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have : (a : ℂ) * (Real.cosh y : ℂ) = M := by exact_mod_cast key
  rw [show (a : ℂ) ^ 2 * (Real.cosh y : ℂ) ^ 2 = ((a : ℂ) * (Real.cosh y : ℂ)) ^ 2 by ring, this]
  ring

/-- **For fold rung `D` the touching angle is the half-width of a level-`(D − 1)` window**: `½ log(r₊/r₋) = ½ log(D − 1)`. -/
theorem foldKerr_touch {D : ℝ} (hD : 2 < D) :
    Real.log (rp (D / 4) (Real.sqrt (D - 1) / 2) / rm (D / 4) (Real.sqrt (D - 1) / 2)) / 2 = Real.log (D - 1) / 2 := by
  obtain ⟨h1, h2⟩ := foldKerr_horizons hD
  rw [h1, h2]; unfold RH.FoldOrbits.spinAxis
  congr 2; field_simp

/-- **For golden Kerr the ergospheres touch at `θ = i log φ`**: `½ log(r₊/r₋) = log φ`. -/
theorem golden_touch {M : ℝ} (hM : 0 < M) :
    Real.log (rp M (2 * M / Real.sqrt 5) / rm M (2 * M / Real.sqrt 5)) / 2 = Real.log Real.goldenRatio := by
  obtain ⟨-, -, hlt, hk⟩ := golden_kerr hM
  have ha : 0 < 2 * M / Real.sqrt 5 := by positivity
  rw [← kappa_ratio hlt ha, hk, Real.log_pow]; push_cast; ring

end Ergospheres

section Compression

open RH.Thesis

/-- **Blueshift compresses the signal**: a level-`x` window run through the boost for a time `T` at rate `κ`, `w ↦ g(e^{κT} w)`, is a
level-`x^{e^{−κT}}` window: its support half-width `½ log x` shrinks by `e^{−κT}`. -/
theorem compress_window {x : ℝ} (hx : 0 < x) (κ T : ℝ) {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow (x ^ Real.exp (-(κ * T))) (fun w => g (Real.exp (κ * T) * w)) := by
  refine RH.Hammer.WeilCohnElkies.isWindow_comp_mul hg (Real.exp_pos _) ?_
  rw [Real.log_rpow hx, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Compressed long enough, the level is at the base**: for `1 < x` and `0 < κ`, once `T ≥ log(log x / log 2)/κ` the compressed level
`x^{e^{−κT}}` lies in `(1, 2]`. -/
theorem compress_level {x κ : ℝ} (hx : 1 < x) (hκ : 0 < κ) {T : ℝ}
    (hT : Real.log (Real.log x / Real.log 2) / κ ≤ T) :
    1 < x ^ Real.exp (-(κ * T)) ∧ x ^ Real.exp (-(κ * T)) ≤ 2 := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.one_lt_rpow hx (Real.exp_pos _), ?_⟩
  have h1 : Real.log (Real.log x / Real.log 2) ≤ κ * T := by
    rw [div_le_iff₀ hκ] at hT; linarith
  have h2 : Real.log x / Real.log 2 ≤ Real.exp (κ * T) := by
    rw [← Real.exp_log (div_pos hlx hl2)]; exact Real.exp_le_exp.mpr h1
  rw [div_le_iff₀ hl2] at h2
  have h3 : Real.exp (-(κ * T)) * Real.log x ≤ Real.log 2 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
  exact Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log x) (Real.exp (-(κ * T)))])

/-- **The compressed signal reads no primes**: for a level-`x` window `g`, `1 < x`, `0 < κ` and `T ≥ log(log x / log 2)/κ`, the compressed
signal `g_T(w) = g(e^{κT} w)` at its level `x_T = x^{e^{−κT}}` has `primeComb x_T g_T = 0`, and `poleMoment g_T = 0` gives
`0 ≤ weilForm x_T g_T`. -/
theorem compress_to_base {x κ : ℝ} (hx : 1 < x) (hκ : 0 < κ) {T : ℝ}
    (hT : Real.log (Real.log x / Real.log 2) / κ ≤ T) {g : ℝ → ℝ} (hg : IsWindow x g) :
    primeComb (x ^ Real.exp (-(κ * T))) (fun w => g (Real.exp (κ * T) * w)) = 0 ∧
      (poleMoment (fun w => g (Real.exp (κ * T) * w)) = 0 →
        0 ≤ weilForm (x ^ Real.exp (-(κ * T))) (fun w => g (Real.exp (κ * T) * w))) := by
  obtain ⟨h1, h2⟩ := compress_level hx hκ hT
  have hw := compress_window (by linarith) κ T hg
  exact ⟨RH.Stitch.B2.primeComb_eq_zero_of_le_two h1 h2 _ hw, RH.Stitch.B2.photonFree_le_two _ h1 h2 _ hw⟩

/-- **The signal compresses faster going down**: the inner horizon's rate is `e^{2y}` times the outer horizon's, `y = ½ log(r₊/r₋)` the
touching angle of the ergospheres, so a time `T` at `r₋` compresses as much as a time `e^{2y} T` at `r₊`. -/
theorem inner_rate {M a : ℝ} (h : a < M) (ha : 0 < a) (T : ℝ) :
    km M a = Real.exp (2 * (Real.log (rp M a / rm M a) / 2)) * kp M a ∧
      Real.exp (km M a * T) = Real.exp (kp M a * (Real.exp (2 * (Real.log (rp M a / rm M a) / 2)) * T)) := by
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm (rp_gt_rm h ha)
  have hkp : 0 < kp M a := by
    unfold kp; exact div_pos (sub_pos.mpr (rp_gt_rm h ha)) (by positivity)
  have e : Real.exp (2 * (Real.log (rp M a / rm M a) / 2)) = rp M a / rm M a := by
    rw [show 2 * (Real.log (rp M a / rm M a) / 2) = Real.log (rp M a / rm M a) by ring, Real.exp_log (div_pos hrp hrm)]
  have hkm : km M a = rp M a / rm M a * kp M a := by
    rw [← kappa_ratio h ha, div_mul_cancel₀ _ hkp.ne']
  rw [e]
  refine ⟨hkm, ?_⟩
  rw [hkm]; congr 1; ring

/-- For fold rung `D > 2`: a time `T` of compression at the inner horizon is a time `(D − 1) T` at the outer one. -/
theorem foldKerr_inner_rate {D : ℝ} (hD : 2 < D) (T : ℝ) :
    Real.exp (km (D / 4) (Real.sqrt (D - 1) / 2) * T) = Real.exp (kp (D / 4) (Real.sqrt (D - 1) / 2) * ((D - 1) * T)) := by
  obtain ⟨h1, h2⟩ := foldKerr_kappa hD
  have hD0 : D ≠ 0 := by linarith
  have hD1 : D - 1 ≠ 0 := by linarith
  rw [h1, h2]; congr 1; field_simp

end Compression

section Corner

/-- **Both ergosurfaces sit at `M` at the touching angle**: with `y = ½ log(r₊/r₋)`, `M ± √(M² − a² cosh² y) = M`. -/
theorem corner_radius {M a : ℝ} (h : a < M) (ha : 0 < a) :
    M + Real.sqrt (M ^ 2 - a ^ 2 * Real.cosh (Real.log (rp M a / rm M a) / 2) ^ 2) = M ∧
      M - Real.sqrt (M ^ 2 - a ^ 2 * Real.cosh (Real.log (rp M a / rm M a) / 2) ^ 2) = M := by
  obtain ⟨key, -⟩ := ergo_touch h ha
  have h0 : M ^ 2 - a ^ 2 * Real.cosh (Real.log (rp M a / rm M a) / 2) ^ 2 = 0 := by
    rw [show a ^ 2 * Real.cosh (Real.log (rp M a / rm M a) / 2) ^ 2
      = (a * Real.cosh (Real.log (rp M a / rm M a) / 2)) ^ 2 by ring, key, sub_self]
  rw [h0, Real.sqrt_zero]; constructor <;> ring

/-- **For fold rung `D` the corner is the flip's fixed line**: the ergosurfaces of the rung's Kerr black hole (`M = D/4`,
`a = √(D − 1)/2`) meet at `r = D/4`, and `rungRefl D` fixes `Re s` exactly when `Re s = D/4`. -/
theorem foldKerr_corner {D : ℝ} (hD : 2 < D) :
    D / 4 + Real.sqrt ((D / 4) ^ 2 - (Real.sqrt (D - 1) / 2) ^ 2 *
        Real.cosh (Real.log (rp (D / 4) (Real.sqrt (D - 1) / 2) / rm (D / 4) (Real.sqrt (D - 1) / 2)) / 2) ^ 2) = D / 4 ∧
      ∀ s : ℂ, (RH.FoldOrbits.rungRefl D s).re = s.re ↔ s.re = D / 4 := by
  have ha : 0 < Real.sqrt (D - 1) / 2 := by
    have := Real.sqrt_pos.mpr (show (0:ℝ) < D - 1 by linarith); linarith
  have hlt : Real.sqrt (D - 1) / 2 < D / 4 := by
    have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt (D - 1) - 2), Real.sqrt_nonneg (D - 1)]
  exact ⟨(corner_radius hlt ha).1, RH.FoldOrbits.rungRefl_fixed_iff D⟩

/-- **RH is the statement that no rung corner carries a zero**: `RiemannHypothesis` iff `RungDefinite D` (no zero of
`rungM D w = ζ(w) ζ(w − D/2 + 1)` on `Re w = D/4`) for every `2 < D ≤ 4`, from the `rh_of_rungDefinite` and
`rungDefinite_of_rh`. -/
theorem rh_iff_corner :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D :=
  ⟨fun h _ h2 h4 => RH.FoldOrbits.rungDefinite_of_rh h h2 h4, RH.FoldOrbits.rh_of_rungDefinite⟩

/-- For `D > 2` the rung's inner temperature `κ₋/(2π)` is at most the photon rung's iff `D ≤ 4`. -/
theorem foldKerr_temp_le_photon_iff {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) / (2 * Real.pi) ≤ km (4 / 4) (Real.sqrt (4 - 1) / 2) / (2 * Real.pi) ↔ D ≤ 4 := by
  rw [(foldKerr_kappa hD).1, (foldKerr_photon_rung).1, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **RH in temperature**: `RiemannHypothesis` iff every fold rung `D > 2` whose inner-horizon temperature `κ₋/(2π)` is at most the
photon rung's (`D = 4`, `κ₋ = ½`) has no zero of `rungM D` on its corner line `Re w = D/4`. -/
theorem rh_iff_corner_temperature :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D →
      km (D / 4) (Real.sqrt (D - 1) / 2) / (2 * Real.pi) ≤ km (4 / 4) (Real.sqrt (4 - 1) / 2) / (2 * Real.pi) →
        RH.FoldOrbits.RungDefinite D := by
  rw [rh_iff_corner]
  constructor
  · intro h D hD ht; exact h D hD ((foldKerr_temp_le_photon_iff hD).mp ht)
  · intro h D hD h4; exact h D hD ((foldKerr_temp_le_photon_iff hD).mpr h4)

/-- **The lattice rungs are definite**: `RungDefinite (8k)` for every `k ≥ 1` (so `D = 8, 16, 24, 32`), while
`RungDefinite (8n + 12)` fails for every `n` (`not_rungDefinite_twelve_add`). -/
theorem lattice_rungs :
    (∀ k : ℕ, 1 ≤ k → RH.FoldOrbits.RungDefinite (8 * k)) ∧ (∀ n : ℕ, ¬ RH.FoldOrbits.RungDefinite (8 * n + 12)) := by
  refine ⟨fun k hk => RH.FoldOrbits.rungDefinite_of_gt_four ?_ fun n hn => ?_, RH.FoldOrbits.not_rungDefinite_twelve_add⟩
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · have : (8 * k : ℕ) = 8 * n + 12 := by exact_mod_cast hn
    omega

/-- **The modular surface's resonances are the photon rung's zeros**: for `0 < Re s < ½`, `φ` has a pole at `s` iff
`rungM 4 (2s) = ζ(2s) ζ(2s − 1) = 0` (the factor `ζ(2s − 1)` has `−1 < Re < 0` and does not vanish). -/
theorem photon_rung_resonances {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s ↔ RH.FoldOrbits.rungM 4 (2 * s) = 0 := by
  rw [RH.Paths.Scattering.isPole_phi_iff h0 h1]
  unfold RH.FoldOrbits.rungM
  have e : 2 * s - ((4 : ℝ) : ℂ) / 2 + 1 = 2 * s - 1 := by push_cast; ring
  have hne : riemannZeta (2 * s - 1) ≠ 0 := by
    apply RH.FoldOrbits.zeta_ne_zero_of_re_nonpos
    · simp; linarith
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp at hre
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  rw [e, mul_eq_zero, or_iff_left hne]

/-- **RH iff every modular resonance sits on the photon rung's inner horizon**: `RiemannHypothesis` iff every pole `s` of `φ` with
`0 < Re s < ½` has `Re (2s) = r₋`, the inner horizon of the photon rung's Kerr black hole (`M = 1`, `a = √3/2`, `r₋ = ½`). -/
theorem rh_iff_resonances_inner_horizon :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s →
      (2 * s).re = rm (4 / 4) (Real.sqrt (4 - 1) / 2) := by
  rw [RH.Paths.Scattering.rh_iff_resonances_quarter, (foldKerr_horizons (D := 4) (by norm_num)).2]
  refine forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  have : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  rw [this]; constructor <;> intro h <;> linarith

/-- **The Lax–Phillips rate is half the photon rung's inner-horizon depth**: `(r₋ − M)/2 = −¼` for `M = 1`, `a = √3/2`; `Re μ = −¼` is
the eigenvalue line of `rh_iff_LP_vertical`. -/
theorem lp_rate_inner_depth : (rm (4 / 4) (Real.sqrt (4 - 1) / 2) - 4 / 4) / 2 = -1 / 4 := by
  rw [(foldKerr_horizons (D := 4) (by norm_num)).2]; norm_num

end Corner

end RH.KerrComplexTime
