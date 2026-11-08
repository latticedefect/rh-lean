import Mathlib
import Theorems.Thm_RH_SheetSwap_sigma_apply
import Theorems.Thm_RH_SheetSwap_sigma_r5
import Theorems.Thm_RH_SheetSwap_r5_mul_self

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

end RH.KerrComplexTime
