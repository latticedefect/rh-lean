-- MOVED from intake/raw/plans_2026-11-22/hecke_touch/HawkingRungs.lean@b75b7a677 (whole file, raw).
import Vendor.Nov22.ErgoTemp
import Vendor.Whole.Nov16.HawkingPage

/-!
# Hawking's particle creation on the rungs, taken down to the rest rung

Hawking (1975) traces an outgoing mode of energy `ω` back past a collapsing body. Near the last ray `v₀` it becomes a pure
power `(v₀ − v)^{−iω/κ}` with an imaginary exponent; continuing it around `v₀` multiplies its size by `e^{−πω/κ}`, so
`|α| = e^{πω/κ}|β|`, and with `|α|² ∓ |β|² = 1` the emitted number is `1/(e^{2πω/κ} ∓ 1)` (Planck, Fermi). For a rotating hole
`ω` is replaced by `ω − mΩ`, and at zero temperature only the superradiant modes `ω < mΩ` are emitted.

On the ladder the rung `D` is the Kerr hole `M = D/4`, `a = √(D − 1)/2`, horizons `(D − 1)/2` and `½`. Its surface gravity is
`κ(D) = (D − 2)/(D(D − 1))` (`RH.ErgoTemp.surface_gravity_prime` at `p = D − 1`) and its horizon angular velocity
`Ω(D) = 2/(D √(D − 1))`. Taking the rung down to `D = 2`: `κ → 0`, every mode of positive energy stops being emitted, and only
the superradiant modes `ω < m` survive (`Ω(2) = 1`).

The Hawking–Page side (`RH.HawkingPage`, the theory on `S³` at the rung's Boltzmann variable `y_D = tanh(touch/2)`): Hawking's
`κ(D)` is `2y_D/((1 + y_D²)(D − 1))`, and taken down to `D = 2` the matter's attraction `z(y_D)` vanishes, so every mode of
the holonomy keeps only the Haar repulsion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HawkingRungs

open Filter Topology Complex

/-! ## Hawking's mechanism -/

/-- **The continuation behind Hawking's ratio**: for `x > 0` and real `γ`, the clock `x^{iγ}` has size `1`, and its value at
`−x` on the principal branch (continued through the upper half-plane) has size `e^{−πγ}`. Hawking's (2.21),
`|α| = e^{πω/κ}|β|`, is this at `γ = ω/κ`. On the deep RH route: a zero clock `x^{iγ}` is the same object as Hawking's
redshifted mode. -/
theorem hawking_continuation {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    ‖((x : ℂ)) ^ ((γ : ℂ) * I)‖ = 1 ∧ ‖((-x : ℝ) : ℂ) ^ ((γ : ℂ) * I)‖ = Real.exp (-(Real.pi * γ)) := by
  constructor
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
  · have hne : ((-x : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; linarith
    rw [Complex.norm_cpow_of_ne_zero hne, Complex.arg_ofReal_of_neg (by linarith)]
    simp [Real.exp_neg]

/-- **A zero clock continued Hawking's way**: for a zero `ρ` on the line `Re ρ = ½` and `u > 0`,
`|(−u)^ρ| = √u · e^{−π Im ρ}`. The clocks with `Im ρ > 0` are damped thermally and those with `Im ρ < 0` are amplified, so the
explicit formula's zero sum does not converge when continued this way. On the deep RH route: Hawking's continuation does
not act on the zero sum as a whole. -/
theorem zero_clock_continued {u : ℝ} (hu : 0 < u) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖((-u : ℝ) : ℂ) ^ ρ‖ = Real.sqrt u * Real.exp (-(Real.pi * ρ.im)) := by
  have hne : ((-u : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  rw [Complex.norm_cpow_of_ne_zero hne, Complex.arg_ofReal_of_neg (by linarith), hρ, Complex.norm_real,
    Real.norm_of_nonpos (by linarith), neg_neg, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.exp_neg]

/-- **Planck's factor from Bogoliubov's normalization**: if `A − B = 1` and `A = e^{2πy} B` with `y > 0` (`A = |α|²`,
`B = |β|²` for bosons) then `B = 1/(e^{2πy} − 1)`. Hawking's (2.29) with full absorption. -/
theorem planck_of_bogoliubov {A B y : ℝ} (hy : 0 < y) (h1 : A - B = 1) (h2 : A = Real.exp (2 * Real.pi * y) * B) :
    B = 1 / (Real.exp (2 * Real.pi * y) - 1) := by
  have he : 1 < Real.exp (2 * Real.pi * y) :=
    lt_of_lt_of_le (by linarith [mul_pos (mul_pos two_pos Real.pi_pos) hy]) (Real.add_one_le_exp _)
  have hne : Real.exp (2 * Real.pi * y) - 1 ≠ 0 := by linarith
  rw [eq_div_iff hne]; rw [h2] at h1; linarith

/-- **Fermi's factor**: if `A + B = 1` and `A = e^{2πy} B` (fermions) then `B = 1/(e^{2πy} + 1)`. -/
theorem fermi_of_bogoliubov {A B y : ℝ} (h1 : A + B = 1) (h2 : A = Real.exp (2 * Real.pi * y) * B) :
    B = 1 / (Real.exp (2 * Real.pi * y) + 1) := by
  have hne : Real.exp (2 * Real.pi * y) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hne]; rw [h2] at h1; linarith

/-- **Planck's factor is a Gamma value**: `|Γ(iy)|² = π/(y sinh(πy))` for `y > 0`, so
`1/(e^{2πy} − 1) = e^{−πy} · y |Γ(iy)|²/(2π)`. The `Γ(1 − iω/κ)` of Hawking's (2.19) carries the thermal weight. -/
theorem gamma_planck {y : ℝ} (hy : 0 < y) :
    ‖Complex.Gamma ((y : ℂ) * I)‖ ^ 2 = Real.pi / (y * Real.sinh (Real.pi * y)) := by
  set z : ℂ := (y : ℂ) * I with hzdef
  have hz : z ≠ 0 := by simp [z, hy.ne']
  have hconj : (starRingEnd ℂ) (Complex.Gamma z) = Complex.Gamma (-z) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [z]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have h1 : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
    rw [show (1 : ℂ) - z = -z + 1 by ring, Complex.Gamma_add_one _ (neg_ne_zero.2 hz)]
  set S : ℝ := Real.sinh (Real.pi * y) with hS
  have hs : S ≠ 0 := (Real.sinh_pos_iff.2 (by positivity)).ne'
  have hsin : Complex.sin (↑Real.pi * z) = I * (S : ℂ) := by
    rw [hzdef, show (↑Real.pi : ℂ) * (↑y * I) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring, Complex.sin_mul_I,
      hS, Complex.ofReal_sinh]
    ring
  rw [h1, hsin] at hrefl
  have hs' : (S : ℂ) ≠ 0 := by exact_mod_cast hs
  have key : Complex.Gamma z * Complex.Gamma (-z) = ((Real.pi / (y * S) : ℝ) : ℂ) := by
    have e1 : Complex.Gamma z * Complex.Gamma (-z) = (Complex.Gamma z * (-z * Complex.Gamma (-z))) / (-z) := by
      field_simp
    rw [e1, hrefl, hzdef]
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast
    field_simp
    ring_nf
    try simp [Complex.I_sq]
  have hn : ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) = Complex.Gamma z * Complex.Gamma (-z) := by
    rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have := hn.trans key
  exact_mod_cast this

/-! ## The rungs' temperatures -/

/-- The surface gravity of the rung `D`: `κ(D) = (D − 2)/(D(D − 1))`; the Hawking temperature is `κ(D)/2π`. -/
def kap (D : ℝ) : ℝ := (D - 2) / (D * (D - 1))

/-- The horizon angular velocity of the rung `D`: `Ω(D) = a/(r₊² + a²) = 2/(D √(D − 1))`. -/
def omg (D : ℝ) : ℝ := 2 / (D * Real.sqrt (D - 1))

/-- **`κ(D)` is the record's surface gravity of the rung**: for `D > 2`, the outer surface gravity of the Kerr hole
`M = D/4`, `a = √(D − 1)/2` is `κ(D)`, and it is `tanh(touch D)/(D − 1)` (`RH.ErgoTemp.surface_gravity_prime`). -/
theorem kap_eq_kp {D : ℝ} (hD : 2 < D) :
    RH.KerrComplexTime.kp (D / 4) (Real.sqrt (D - 1) / 2) = kap D ∧
      kap D = Real.tanh (RH.TouchStep.touch D) / (D - 1) := by
  have h := RH.ErgoTemp.surface_gravity_prime (p := D - 1) (by linarith)
  rw [show D - 1 + 1 = D by ring] at h
  refine ⟨?_, ?_⟩
  · rw [h.1]; unfold kap; rw [show D - 1 - 1 = D - 2 by ring, mul_comm]
  · rw [← h.2, h.1]; unfold kap; rw [show D - 1 - 1 = D - 2 by ring, mul_comm]

/-- **`Ω(D)` is the rung's horizon angular velocity**: `a/(r₊² + a²) = 2/(D √(D − 1))` for the Kerr hole of the rung,
with `r₊ = (D − 1)/2` (`RH.Bootstrap.Kerr.rung_horizons`). -/
theorem omg_eq_kerr {D : ℝ} (hD : 2 < D) :
    (Real.sqrt (D - 1) / 2) / (RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2) ^ 2 + (Real.sqrt (D - 1) / 2) ^ 2) =
      omg D := by
  have h := (RH.Bootstrap.Kerr.rung_horizons (p := D - 1) (by linarith)).1
  rw [show D - 1 + 1 = D by ring] at h
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt (D - 1) := Real.sqrt_pos.2 (by linarith)
  rw [h, show (Real.sqrt (D - 1) / 2) ^ 2 = (D - 1) / 4 by rw [div_pow, hs]; norm_num]
  unfold omg
  have hD0 : 0 < D := by linarith
  have hd1 : 0 < D - 1 := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (D / 2) * hs

theorem kap_eq {D : ℝ} (hD : 2 < D) : kap D = 1 / ((D - 2) + 3 + 2 / (D - 2)) := by
  unfold kap
  have h : D - 2 ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h0 : D ≠ 0 := by linarith
  rw [eq_div_iff (by
    have : 0 < (D - 2) + 3 + 2 / (D - 2) := by have := div_pos two_pos (show 0 < D - 2 by linarith); linarith
    exact this.ne')]
  field_simp; ring

/-- **The rungs' temperature has a mirror**: `κ(D) = 1/(s + 3 + 2/s)` with `s = D − 2`, so `κ` is unchanged by
`s ↦ 2/s`, the rung `D ↦ 2 + 2/(D − 2)`. The rest rung `D = 2` (`s = 0`) mirrors the infinite rung (`s = ∞`). -/
theorem kap_dual {D : ℝ} (hD : 2 < D) : kap (2 + 2 / (D - 2)) = kap D := by
  have hs : 0 < D - 2 := by linarith
  have hD' : 2 < 2 + 2 / (D - 2) := by have := div_pos two_pos hs; linarith
  rw [kap_eq hD', kap_eq hD]
  have : 2 + 2 / (D - 2) - 2 = 2 / (D - 2) := by ring
  rw [this]; congr 1; field_simp; ring

/-- The rungs of the primes `2` and `3` (`D = 3`, `D = 4`) have the same temperature: `κ = 1/6`. -/
theorem kap_three_four : kap 3 = 1 / 6 ∧ kap 4 = 1 / 6 := by unfold kap; norm_num

/-- **The hottest rung**: for `D > 2`, `κ(D) ≤ 3 − 2√2 = (√2 − 1)²`, with equality exactly at `D = 2 + √2`, the mirror's
fixed point. Every rung's temperature is at most `(√2 − 1)²/2π`. -/
theorem kap_le {D : ℝ} (hD : 2 < D) :
    kap D ≤ 3 - 2 * Real.sqrt 2 ∧ (kap D = 3 - 2 * Real.sqrt 2 ↔ D = 2 + Real.sqrt 2) := by
  have hs : 0 < D - 2 := by linarith
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hr : 0 < Real.sqrt 2 := by positivity
  set s := D - 2 with hsdef
  have hk : kap D = s / (s ^ 2 + 3 * s + 2) := by unfold kap; rw [hsdef]; congr 1; ring
  have hden : 0 < s ^ 2 + 3 * s + 2 := by positivity
  have key : 3 - 2 * Real.sqrt 2 - s / (s ^ 2 + 3 * s + 2) =
      (3 - 2 * Real.sqrt 2) * (s - Real.sqrt 2) ^ 2 / (s ^ 2 + 3 * s + 2) := by
    field_simp; nlinarith [h2]
  have hpos : 0 < 3 - 2 * Real.sqrt 2 := by nlinarith [h2]
  rw [hk]
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : 0 ≤ (3 - 2 * Real.sqrt 2) * (s - Real.sqrt 2) ^ 2 / (s ^ 2 + 3 * s + 2) := by positivity
    linarith
  · have h0 : (3 - 2 * Real.sqrt 2) * (s - Real.sqrt 2) ^ 2 / (s ^ 2 + 3 * s + 2) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · linarith
      · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0; linarith
    · linarith
  · have hs2 : s = Real.sqrt 2 := by rw [hsdef]; linarith
    have : (3 - 2 * Real.sqrt 2) * (s - Real.sqrt 2) ^ 2 / (s ^ 2 + 3 * s + 2) = 0 := by rw [hs2]; simp
    linarith

/-- **Going down the rungs the hole goes cold**: `κ(D) → 0⁺` as `D → 2⁺`. -/
theorem kap_cold : Tendsto kap (𝓝[>] 2) (𝓝[>] 0) := by
  have hc : ContinuousWithinAt kap (Set.Ioi 2) 2 := by
    unfold kap
    exact ((continuous_id.sub continuous_const).continuousAt.div
      (continuous_id.mul (continuous_id.sub continuous_const)).continuousAt (by norm_num)).continuousWithinAt
  have h0 : kap 2 = 0 := by unfold kap; norm_num
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa [h0] using hc.tendsto
  · filter_upwards [self_mem_nhdsWithin] with D hD
    simp only [Set.mem_Ioi] at hD ⊢
    unfold kap; apply div_pos (by linarith); nlinarith

theorem kap_inv_atTop : Tendsto (fun D => (kap D)⁻¹) (𝓝[>] 2) atTop := tendsto_inv_nhdsGT_zero.comp kap_cold

/-- The rest rung's horizon turns at `Ω(2) = 1`. -/
theorem omg_two : omg 2 = 1 := by unfold omg; norm_num

theorem omg_cont : Tendsto omg (𝓝[>] 2) (𝓝 1) := by
  have hc : ContinuousAt omg 2 := by
    unfold omg
    refine continuousAt_const.div (continuousAt_id.mul
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_id.sub continuousAt_const))) ?_
    norm_num
  rw [← omg_two]; exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-! ## Hawking at the rungs, taken down -/

/-- **Taken down to the rest rung, the hole stops emitting**: for every energy `ω > 0`, Hawking's number
`1/(e^{2πω/κ(D)} − 1)` tends to `0` as `D → 2⁺`. On the deep RH route: going down the rungs removes the radiated clocks
rather than restoring the bare ones. -/
theorem planck_cold {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun D => 1 / (Real.exp (2 * Real.pi * ω / kap D) - 1)) (𝓝[>] 2) (𝓝 0) := by
  have h1 : Tendsto (fun D => 2 * Real.pi * ω * (kap D)⁻¹) (𝓝[>] 2) atTop :=
    kap_inv_atTop.const_mul_atTop (by positivity)
  have h2 := tendsto_atTop_add_const_right _ (-1 : ℝ) (Real.tendsto_exp_atTop.comp h1)
  have h3 := tendsto_inv_atTop_zero.comp h2
  refine h3.congr fun D => ?_
  simp [Function.comp, div_eq_mul_inv, sub_eq_add_neg]

/-- **What survives at the rest rung is superradiance**: for `ω < m`, Hawking's rotating factor
`1/(e^{2π(ω − mΩ(D))/κ(D)} − 1)` tends to `−1` as `D → 2⁺`, so the boson number `∓Γ` stays: the Starobinsky–Unruh
emission of Hawking's (3.4) at zero temperature, in the band `ω < mΩ(2) = m`. -/
theorem superradiance_survives {ω m : ℝ} (hωm : ω < m) :
    Tendsto (fun D => 1 / (Real.exp (2 * Real.pi * (ω - m * omg D) / kap D) - 1)) (𝓝[>] 2) (𝓝 (-1)) := by
  have hf : Tendsto (fun D => 2 * Real.pi * (ω - m * omg D)) (𝓝[>] 2) (𝓝 (2 * Real.pi * (ω - m * 1))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul omg_cont)).const_mul _
  have hneg : 2 * Real.pi * (ω - m * 1) < 0 := by
    have := Real.pi_pos; nlinarith
  have h1 : Tendsto (fun D => 2 * Real.pi * (ω - m * omg D) * (kap D)⁻¹) (𝓝[>] 2) atBot :=
    hf.neg_mul_atTop hneg kap_inv_atTop
  have h2 := (Real.tendsto_exp_atBot.comp h1).sub_const 1
  have h3 := h2.inv₀ (by norm_num : (0 : ℝ) - 1 ≠ 0)
  have e : ((0 : ℝ) - 1)⁻¹ = -1 := by norm_num
  rw [e] at h3
  refine h3.congr fun D => ?_
  simp [Function.comp, div_eq_mul_inv]

/-! ## The Hawking–Page side, taken down -/

/-- **Hawking's temperature in the Hawking–Page variable**: for `D > 2`, `κ(D) = 2y/((1 + y²)(D − 1))` with
`y = y_D = (√(D − 1) − 1)/(√(D − 1) + 1)` (`RH.HawkingPage.yRung`, `= tanh(touch/2)`). -/
theorem kap_of_yRung {D : ℝ} (hD : 2 < D) :
    kap D = 2 * RH.HawkingPage.yRung D / ((1 + RH.HawkingPage.yRung D ^ 2) * (D - 1)) := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hr : 1 < Real.sqrt (D - 1) := RH.HawkingPage.one_lt_sqrt hD
  unfold kap RH.HawkingPage.yRung
  obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt (D - 1) := ⟨_, rfl⟩
  rw [← hrdef] at hs hr ⊢
  have hD' : D = r ^ 2 + 1 := by linarith
  subst hD'
  have h1 : r + 1 ≠ 0 := by linarith
  have h2 : r ^ 2 + 1 - 1 ≠ 0 := by nlinarith
  have h3 : r ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem yRung_cold : Tendsto RH.HawkingPage.yRung (𝓝[>] 2) (𝓝 0) := by
  have hc : ContinuousAt RH.HawkingPage.yRung 2 := by
    unfold RH.HawkingPage.yRung
    have hs : ContinuousAt (fun D : ℝ => Real.sqrt (D - 1)) 2 :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    refine (hs.sub continuousAt_const).div (hs.add continuousAt_const) ?_
    norm_num
  have h0 : RH.HawkingPage.yRung 2 = 0 := by unfold RH.HawkingPage.yRung; norm_num
  rw [← h0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Taken down to the rest rung, the matter lets go**: the single-letter partition function `z(y_D)` of the theory on `S³`
tends to `0` as `D → 2⁺`, so the Polyakov loop's mass `1 − z(y_D)` tends to `1`: only the Haar repulsion of the holonomy's
eigenvalues is left. On the deep RH route: the rest rung of the Hawking–Page dictionary is the Haar-random unitary
matrix. -/
theorem zRung_cold :
    Tendsto (fun D => RH.HawkingPage.z (RH.HawkingPage.yRung D)) (𝓝[>] 2) (𝓝 0) ∧
      Tendsto (fun D => 1 - RH.HawkingPage.z (RH.HawkingPage.yRung D)) (𝓝[>] 2) (𝓝 1) := by
  have hz : ContinuousAt RH.HawkingPage.z 0 := by
    unfold RH.HawkingPage.z
    refine ((continuousAt_const.mul (continuousAt_id.pow 2)).mul (continuousAt_const.sub continuousAt_id)).div
      ((continuousAt_const.sub continuousAt_id).pow 3) ?_
    norm_num
  have hz0 : RH.HawkingPage.z 0 = 0 := by unfold RH.HawkingPage.z; norm_num
  have h1 : Tendsto (fun D => RH.HawkingPage.z (RH.HawkingPage.yRung D)) (𝓝[>] 2) (𝓝 0) := by
    have := hz.tendsto.comp yRung_cold
    rwa [hz0] at this
  refine ⟨h1, ?_⟩
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-! ## The gravitational Hawking–Page point on the ladder -/

/-- The temperature of the five-dimensional anti-de Sitter black hole of horizon radius `r` (AdS radius `1`):
`T(r) = (2r² + 1)/(2πr)`. Its minimum `√2/π` and its value `3/(2π)` at `r = 1` are the `T_min` and `T_HP` of the
Hawking–Page paper's eq. (1). -/
def tAdS (r : ℝ) : ℝ := (2 * r ^ 2 + 1) / (2 * Real.pi * r)

/-- **The rung's temperature is the AdS black hole's**: for `D > 2`, `1/κ(D) = 3 + 2π T(r)` with `r = (D − 2)/2`. On the
deep RH route: the Kerr ladder and the AdS₅ black holes of the Hawking–Page problem are one family. -/
theorem kap_eq_ads {D : ℝ} (hD : 2 < D) : kap D = 1 / (3 + 2 * Real.pi * tAdS ((D - 2) / 2)) := by
  have hs : 0 < D - 2 := by linarith
  rw [kap_eq hD]
  unfold tAdS
  congr 1
  field_simp
  ring

/-- **Small and large black holes pair up as the rungs do**: `T(1/(2r)) = T(r)` for `r > 0`, the pairing `r r′ = ½` of the
AdS small and large black holes at one temperature; at `r = (D − 2)/2` it is the rung mirror `D − 2 ↦ 2/(D − 2)`
(`kap_dual`). -/
theorem ads_pair {r : ℝ} (hr : 0 < r) : tAdS (1 / (2 * r)) = tAdS r := by
  unfold tAdS
  have := Real.pi_pos
  field_simp
  ring

/-- **The coldest AdS black hole is the hottest rung**: `T(r) ≥ √2/π` for `r > 0`, with equality exactly at `r = 1/√2`,
which is `r = (D − 2)/2` at `D = 2 + √2` (`kap_le`). -/
theorem ads_min {r : ℝ} (hr : 0 < r) :
    Real.sqrt 2 / Real.pi ≤ tAdS r ∧ (tAdS r = Real.sqrt 2 / Real.pi ↔ r = Real.sqrt 2 / 2) := by
  have hpi := Real.pi_pos
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have key : tAdS r - Real.sqrt 2 / Real.pi = (Real.sqrt 2 * r - 1) ^ 2 / (2 * Real.pi * r) := by
    unfold tAdS; field_simp; nlinarith [h2]
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : 0 ≤ (Real.sqrt 2 * r - 1) ^ 2 / (2 * Real.pi * r) := by positivity
    linarith
  · have h0 : (Real.sqrt 2 * r - 1) ^ 2 / (2 * Real.pi * r) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have h1 : Real.sqrt 2 * r = 1 := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0]
      field_simp
      nlinarith [h2]
    · nlinarith
  · have h1 : Real.sqrt 2 * r - 1 = 0 := by rw [h]; nlinarith [h2]
    have : (Real.sqrt 2 * r - 1) ^ 2 / (2 * Real.pi * r) = 0 := by rw [h1]; simp
    linarith

/-- **The Hawking–Page point is the photon rung**: the AdS black hole of radius `r = 1` (the AdS radius), where
Hawking and Page put the transition at `T_HP = 3/(2π)`, is `r = (D − 2)/2` at `D = 4`; its small partner `r = ½` is the rung
`D = 3`. Both have `κ = 1/6` (`kap_three_four`). -/
theorem hawkingPage_photon_rung :
    tAdS ((4 - 2) / 2) = 3 / (2 * Real.pi) ∧ tAdS ((3 - 2) / 2) = 3 / (2 * Real.pi) ∧
      1 / (3 + 2 * Real.pi * (3 / (2 * Real.pi))) = 1 / 6 := by
  have := Real.pi_pos
  unfold tAdS
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Free and gravitational Hawking–Page agree on the ladder**: for `D > 2`, the free theory on `S³` is confined at the
rung (`z(y_D) ≤ 1`, `RH.HawkingPage.confined_iff`) exactly when the rung's AdS black hole is no larger than the AdS radius,
`(D − 2)/2 ≤ 1`, the side where thermal AdS dominates in Hawking and Page's gravity. On the deep RH route: the confined
rungs `2 < D < 4`, where `rh_iff_confined_rungs` puts RH, are the small black holes. -/
theorem confined_iff_small_bh {D : ℝ} (hD : 2 < D) :
    RH.HawkingPage.z (RH.HawkingPage.yRung D) ≤ 1 ↔ (D - 2) / 2 ≤ 1 := by
  rw [RH.HawkingPage.confined_iff hD]
  constructor <;> intro h <;> linarith

/-! ## Below the rest rung -/

/-- **The Polyakov loop's mass on the whole ladder from `1D` up**: for `D ≥ 1`, `1 − z(y_D) = √(D − 1)(4 − D)/2`
(`RH.HawkingPage.polyakovMass_rung` holds below the rest rung too; there `y_D ≤ 0`). -/
theorem polyakovMass_low {D : ℝ} (hD : 1 ≤ D) :
    1 - RH.HawkingPage.z (RH.HawkingPage.yRung D) = Real.sqrt (D - 1) * (4 - D) / 2 := by
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith), rfl⟩
  unfold RH.HawkingPage.z RH.HawkingPage.yRung; rw [hdef]
  have hD' : D = t ^ 2 + 1 := by linarith
  rw [hD']
  have a2 : t + 1 ≠ 0 := by linarith
  have e : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  have e3 : 3 - (t - 1) / (t + 1) = (2 * t + 4) / (t + 1) := by field_simp; ring
  rw [e, e3]; field_simp; ring

/-- **`1D` is a Hagedorn point**: `y₁ = −1` and `z(y₁) = 1`. It is the root `y = −1` of the Hagedorn cubic
`(y + 1)(y² − 4y + 1) = 0` (the paper's eq. 14), the one the paper sets aside. -/
theorem hagedorn_one : RH.HawkingPage.yRung 1 = -1 ∧ RH.HawkingPage.z (RH.HawkingPage.yRung 1) = 1 := by
  have hy : RH.HawkingPage.yRung 1 = -1 := by unfold RH.HawkingPage.yRung; norm_num
  refine ⟨hy, ?_⟩
  rw [hy]; unfold RH.HawkingPage.z; norm_num

/-- **The rest rung is the most confined**: for `D ≥ 1`, the Polyakov loop's mass is at most `1`, with equality exactly at
`D = 2` (`t = √(D − 1) = φ⁰ = 1`); it vanishes at the two Hagedorn points `D = 1` and `D = 4`. -/
theorem polyakovMass_le_one {D : ℝ} (hD : 1 ≤ D) :
    1 - RH.HawkingPage.z (RH.HawkingPage.yRung D) ≤ 1 ∧
      (1 - RH.HawkingPage.z (RH.HawkingPage.yRung D) = 1 ↔ D = 2) := by
  rw [polyakovMass_low hD]
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith), rfl⟩
  rw [hdef]
  have hD' : D = t ^ 2 + 1 := by linarith
  subst hD'
  have key : 1 - t * (4 - (t ^ 2 + 1)) / 2 = (t - 1) ^ 2 * (t + 2) / 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (t - 1)], ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : (t - 1) ^ 2 * (t + 2) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · have : t = 1 := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0]
      subst this; norm_num
    · linarith
  · have : t ^ 2 = 1 := by linarith
    have ht1 : t = 1 := by nlinarith
    subst ht1; norm_num

/-- **Inverting the touch flips the fermion sign**: for `t > 0`, `y` at the rung `1 + 1/t²` is minus `y` at `1 + t²`. The band
`1 < D < 2` is the image of `D > 2` under `t ↦ 1/t`, and there `y_D < 0`, the sign of the windings with the fermion sign
(`RH.HawkingPage.z_twisted_lt_one`). -/
theorem yRung_inv {t : ℝ} (ht : 0 < t) :
    RH.HawkingPage.yRung (1 + 1 / t ^ 2) = -RH.HawkingPage.yRung (1 + t ^ 2) := by
  unfold RH.HawkingPage.yRung
  rw [show 1 + 1 / t ^ 2 - 1 = (1 / t) ^ 2 by ring, show 1 + t ^ 2 - 1 = t ^ 2 by ring,
    Real.sqrt_sq (by positivity), Real.sqrt_sq ht.le]
  field_simp
  ring

/-- **`1/φ` on the ladder**: the golden pair of rungs `D = 1 + φ^{±2}` (the roots of `D² − 5D + 5 = 0`) has `t = φ^{±1}`,
`y = ±φ⁻³`, and Polyakov masses `1/(2φ)` and `φ/2` (`= sin 18°`, `cos 36°`). -/
theorem golden_pair :
    (1 + Real.goldenRatio ^ 2) ^ 2 - 5 * (1 + Real.goldenRatio ^ 2) + 5 = 0 ∧
      (1 + Real.goldenRatio⁻¹ ^ 2) ^ 2 - 5 * (1 + Real.goldenRatio⁻¹ ^ 2) + 5 = 0 ∧
      RH.HawkingPage.yRung (1 + Real.goldenRatio ^ 2) = Real.goldenRatio⁻¹ ^ 3 ∧
      RH.HawkingPage.yRung (1 + Real.goldenRatio⁻¹ ^ 2) = -Real.goldenRatio⁻¹ ^ 3 ∧
      1 - RH.HawkingPage.z (RH.HawkingPage.yRung (1 + Real.goldenRatio ^ 2)) = 1 / (2 * Real.goldenRatio) ∧
      1 - RH.HawkingPage.z (RH.HawkingPage.yRung (1 + Real.goldenRatio⁻¹ ^ 2)) = Real.goldenRatio / 2 := by
  have hg := Real.goldenRatio_sq
  have hp := Real.goldenRatio_pos
  have hy' := yRung_inv hp
  have m1 := polyakovMass_low (D := 1 + Real.goldenRatio ^ 2) (by nlinarith)
  have m2 := polyakovMass_low (D := 1 + Real.goldenRatio⁻¹ ^ 2) (by have := sq_nonneg Real.goldenRatio⁻¹; linarith)
  unfold RH.HawkingPage.yRung at hy' m1 m2 ⊢
  generalize Real.goldenRatio = g at hg hp hy' m1 m2 ⊢
  have hne : g ≠ 0 := hp.ne'
  have hinv : g⁻¹ = g - 1 := by field_simp; nlinarith [hg]
  have hs1 : Real.sqrt (1 + g ^ 2 - 1) = g := by rw [show 1 + g ^ 2 - 1 = g ^ 2 by ring, Real.sqrt_sq hp.le]
  have hs2 : Real.sqrt (1 + g⁻¹ ^ 2 - 1) = g⁻¹ := by
    rw [show 1 + g⁻¹ ^ 2 - 1 = g⁻¹ ^ 2 by ring, Real.sqrt_sq (inv_nonneg.2 hp.le)]
  have hy : (Real.sqrt (1 + g ^ 2 - 1) - 1) / (Real.sqrt (1 + g ^ 2 - 1) + 1) = g⁻¹ ^ 3 := by
    rw [hs1, show g + 1 = g ^ 2 by linarith, show g - 1 = g⁻¹ from hinv.symm]
    ring
  rw [hs1] at m1
  rw [hs2] at m2
  rw [show (1 : ℝ) / g ^ 2 = g⁻¹ ^ 2 by field_simp] at hy'
  refine ⟨by linear_combination (g ^ 2 + g - 1) * hg, ?_, hy, by rw [hy', hy], ?_, ?_⟩
  · rw [hinv]; linear_combination (g ^ 2 - 3 * g + 1) * hg
  · rw [hs1, m1, eq_div_iff (by positivity)]; linear_combination (-g ^ 2 - g + 1) * hg
  · rw [hs2, m2, hinv]; linear_combination (2 - g) / 2 * hg

/-- **The functional equation's reflection is time reversal on the AdS side**: `T(−r) = −T(r)`, and `D ↦ 4 − D` is
`r = (D − 2)/2 ↦ −r`. For every `D ≠ 2`, `D(D − 1)/(D − 2) = 3 + 2π T((D − 2)/2)` (`= 1/κ(D)` where `κ` is defined). -/
theorem tAdS_neg (r : ℝ) : tAdS (-r) = -tAdS r := by unfold tAdS; rw [neg_sq]; ring

theorem inv_kap_ads {D : ℝ} (hD : D ≠ 2) : D * (D - 1) / (D - 2) = 3 + 2 * Real.pi * tAdS ((D - 2) / 2) := by
  have hs : D - 2 ≠ 0 := sub_ne_zero.2 hD
  have := Real.pi_pos
  unfold tAdS
  field_simp
  ring

/-- **`1D` and `0D` are the Hawking–Page pair at negative temperature**: the rungs `D = 1, 0` are `r = −½, −1`, the reflection
`r ↦ −r` of the Hawking–Page pair `D = 3, 4`, at `T = −3/(2π) = −T_HP`, where `1/κ = 0`. -/
theorem low_hawkingPage_pair :
    tAdS ((1 - 2) / 2) = -(3 / (2 * Real.pi)) ∧ tAdS ((0 - 2) / 2) = -(3 / (2 * Real.pi)) ∧
      (1 : ℝ) * (1 - 1) / (1 - 2) = 0 ∧ (0 : ℝ) * (0 - 1) / (0 - 2) = 0 := by
  have := Real.pi_pos
  unfold tAdS
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> field_simp <;> ring

/-- **Below the rest rung the horizons swap**: for `1 ≤ D < 2` the Kerr hole of the rung (`M = D/4`, `a = √(D − 1)/2`) has
outer horizon `½` and inner horizon `(D − 1)/2`, and its outer surface gravity is `(2 − D)/D > 0`; `κ(D) = (D − 2)/(D(D − 1))`
is there the inner horizon's, negative. -/
theorem low_horizons {D : ℝ} (h1 : 1 ≤ D) (h2 : D < 2) :
    RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2) = 1 / 2 ∧
      RH.KerrComplexTime.rm (D / 4) (Real.sqrt (D - 1) / 2) = (D - 1) / 2 ∧
      RH.KerrComplexTime.kp (D / 4) (Real.sqrt (D - 1) / 2) = (2 - D) / D := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hsq : (Real.sqrt (D - 1) / 2) ^ 2 = (D - 1) / 4 := by rw [div_pow, hs]; norm_num
  have hd : RH.KerrComplexTime.D (D / 4) (Real.sqrt (D - 1) / 2) = (2 - D) / 4 := by
    unfold RH.KerrComplexTime.D
    rw [hsq, show (D / 4) ^ 2 - (D - 1) / 4 = ((2 - D) / 4) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hp : RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2) = 1 / 2 := by
    unfold RH.KerrComplexTime.rp; rw [hd]; ring
  have hm : RH.KerrComplexTime.rm (D / 4) (Real.sqrt (D - 1) / 2) = (D - 1) / 2 := by
    unfold RH.KerrComplexTime.rm; rw [hd]; ring
  refine ⟨hp, hm, ?_⟩
  unfold RH.KerrComplexTime.kp
  rw [hp, hm, hsq]
  have hD : D ≠ 0 := by linarith
  rw [show 2 * ((1 / 2 : ℝ) ^ 2 + (D - 1) / 4) = D / 2 by ring,
    show (1 / 2 : ℝ) - (D - 1) / 2 = (2 - D) / 2 by ring]
  field_simp

theorem kap_neg_band {D : ℝ} (h1 : 1 < D) (h2 : D < 2) : kap D < 0 := by
  unfold kap
  exact div_neg_of_neg_of_pos (by linarith) (by nlinarith)

/-- **Born and Ward**: a Bogoliubov pair with `|α|² − |β|² = 1` (bosons: unitarity, the Ward identity of the transform) and
`|α|² = e^{2πy}|β|²` (Hawking's ratio) has `|β|² ≥ 0` (Born) only if `y > 0`: a boson mode of energy `ω > 0` can be thermal
only at positive surface gravity. For fermions (`|α|² + |β|² = 1`) every `y` gives `0 < |β|² < 1`. On the band `1 < D < 2`,
where `κ(D) < 0` (`kap_neg_band`) and `y_D < 0` (`yRung_inv`), only the fermion-sign modes are allowed. -/
theorem born_ward {A B y : ℝ} (h2 : A = Real.exp (2 * Real.pi * y) * B) :
    ((A - B = 1 ∧ 0 ≤ B) → 0 < y) ∧ (A + B = 1 → 0 < B ∧ B < 1) := by
  refine ⟨fun ⟨h1, hB⟩ => ?_, fun h1 => ?_⟩
  · have hB' : B * (Real.exp (2 * Real.pi * y) - 1) = 1 := by rw [h2] at h1; linarith
    have hpos : 0 < Real.exp (2 * Real.pi * y) - 1 := by
      rcases hB.lt_or_eq with hB | hB
      · by_contra hn; push Not at hn; nlinarith
      · rw [← hB] at hB'; simp at hB'
    have h3 : Real.exp 0 < Real.exp (2 * Real.pi * y) := by rw [Real.exp_zero]; linarith
    have h4 := Real.exp_lt_exp.1 h3
    by_contra hn; push Not at hn
    nlinarith [Real.pi_pos]
  · have he := Real.exp_pos (2 * Real.pi * y)
    have hB : B = 1 / (Real.exp (2 * Real.pi * y) + 1) := by
      rw [eq_div_iff (by positivity)]; rw [h2] at h1; linarith
    rw [hB]
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

/-! ## Natural units: area, the first law, and the horizon's speed -/

/-- **Hawking's first law along the ladder above the rest rung**: for `D > 2`, with `M = D/4`, area `A = πD(D − 1)`,
`J = Ma = D√(D − 1)/8`, `dM = (κ/8π) dA + Ω dJ` holds along the rungs (his eq. 3.1 with `Q = 0`, units `G = c = ħ = k = 1`). -/
theorem first_law_high {D : ℝ} (hD : 2 < D) :
    HasDerivAt (fun E => Real.pi * E * (E - 1)) (Real.pi * (2 * D - 1)) D ∧
      HasDerivAt (fun E => E * Real.sqrt (E - 1) / 8) ((3 * D - 2) / (16 * Real.sqrt (D - 1))) D ∧
      (1 : ℝ) / 4 = kap D / (8 * Real.pi) * (Real.pi * (2 * D - 1)) +
        omg D * ((3 * D - 2) / (16 * Real.sqrt (D - 1))) := by
  have hs0 : 0 < Real.sqrt (D - 1) := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have := ((hasDerivAt_id' D).const_mul Real.pi).mul ((hasDerivAt_id' D).sub_const 1)
    exact this.congr_deriv (by ring)
  · have hsq : HasDerivAt (fun E => Real.sqrt (E - 1)) (1 / (2 * Real.sqrt (D - 1))) D :=
      ((hasDerivAt_id' D).sub_const 1).sqrt (by linarith)
    have := ((hasDerivAt_id' D).mul hsq).div_const 8
    refine this.congr_deriv ?_
    field_simp
    nlinarith [hs]
  · unfold kap omg
    have hD0 : 0 < D := by linarith
    have hd1 : 0 < D - 1 := by linarith
    have := Real.pi_pos
    field_simp
    nlinarith [hs]

/-- **The first law below the rest rung**, with the outer horizon `½` (`low_horizons`): for `1 < D < 2`, area `A = πD`,
`κ = (2 − D)/D`, `Ω = a/(r₊² + a²) = 2√(D − 1)/D`, and `1/4 = (κ/8π) A′ + Ω J′`. -/
theorem first_law_low {D : ℝ} (h1 : 1 < D) (h2 : D < 2) :
    (1 : ℝ) / 4 = (2 - D) / D / (8 * Real.pi) * Real.pi +
      (2 * Real.sqrt (D - 1) / D) * ((3 * D - 2) / (16 * Real.sqrt (D - 1))) := by
  have hs0 : 0 < Real.sqrt (D - 1) := Real.sqrt_pos.2 (by linarith)
  have hD0 : 0 < D := by linarith
  have := Real.pi_pos
  field_simp
  ring

/-- **The horizon turns at the speed of light only at the rest rung**: the horizon's equatorial speed `a/r₊` (units `c = 1`)
is `1/√(D − 1)` above the rest rung and `√(D − 1)` below it (`low_horizons`), so it is `min(t, 1/t)` with `t = √(D − 1)`:
`c = φ⁰` at `D = 2`, and `1/φ` at both golden rungs `1 + φ^{±2}`. -/
theorem horizon_speed :
    (∀ D : ℝ, 2 < D → (Real.sqrt (D - 1) / 2) / RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2) =
      1 / Real.sqrt (D - 1)) ∧
    (∀ D : ℝ, 1 ≤ D → D < 2 → (Real.sqrt (D - 1) / 2) / RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2) =
      Real.sqrt (D - 1)) ∧
    (Real.sqrt (2 - 1) / 2) / RH.KerrComplexTime.rp (2 / 4) (Real.sqrt (2 - 1) / 2) = 1 ∧
    1 / Real.sqrt (1 + Real.goldenRatio ^ 2 - 1) = Real.goldenRatio⁻¹ ∧ Real.sqrt (1 + Real.goldenRatio⁻¹ ^ 2 - 1) = Real.goldenRatio⁻¹ := by
  have hp := Real.goldenRatio_pos
  refine ⟨fun D hD => ?_, fun D h1 h2 => ?_, ?_, ?_, ?_⟩
  · have h := (RH.Bootstrap.Kerr.rung_horizons (p := D - 1) (by linarith)).1
    rw [show D - 1 + 1 = D by ring] at h
    rw [h]
    have hs0 : 0 < Real.sqrt (D - 1) := Real.sqrt_pos.2 (by linarith)
    have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
    rw [show (D - 1) / 2 = Real.sqrt (D - 1) ^ 2 / 2 by rw [hs]]
    field_simp
  · rw [(low_horizons h1 h2).1]; ring
  · have hd : RH.KerrComplexTime.D (2 / 4) (Real.sqrt (2 - 1) / 2) = 0 := by
      unfold RH.KerrComplexTime.D; norm_num
    unfold RH.KerrComplexTime.rp; rw [hd]; norm_num
  · rw [show 1 + Real.goldenRatio ^ 2 - 1 = Real.goldenRatio ^ 2 by ring, Real.sqrt_sq hp.le, one_div]
  · rw [show 1 + Real.goldenRatio⁻¹ ^ 2 - 1 = Real.goldenRatio⁻¹ ^ 2 by ring, Real.sqrt_sq (inv_nonneg.2 hp.le)]

/-! ## The external field compressed: the rest rung is the near-BPS limit -/

/-- **The compressed temperature along the ladder**: for `D > 2`, `κ(D)/(1 − Ω(D)) = (t + 1)/(t(t² + t + 2))` with
`t = √(D − 1)`. In Hawking's factor `e^{2π(ω − mΩ)/κ}` the rotation `Ω` is the external field (the chemical potential of the
charge `m`), and this ratio is the temperature measured against how far that field is from `1`. -/
theorem compressed_ratio {D : ℝ} (hD : 2 < D) :
    kap D / (1 - omg D) = (Real.sqrt (D - 1) + 1) / (Real.sqrt (D - 1) * (Real.sqrt (D - 1) ^ 2 + Real.sqrt (D - 1) + 2)) := by
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 1 < t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, RH.HawkingPage.one_lt_sqrt hD, Real.sq_sqrt (by linarith), rfl⟩
  have hD' : D = t ^ 2 + 1 := by linarith
  have ht0 : t ≠ 0 := by linarith
  have h1 : t - 1 ≠ 0 := by linarith
  have h4 : t ^ 2 + t + 2 ≠ 0 := by nlinarith
  have h5 : t ^ 2 + 1 ≠ 0 := by positivity
  have e1 : kap D = (t - 1) * (t + 1) / ((t ^ 2 + 1) * t ^ 2) := by
    unfold kap; rw [hD']; congr 1 <;> ring
  have e2 : 1 - omg D = (t - 1) * (t ^ 2 + t + 2) / ((t ^ 2 + 1) * t) := by
    unfold omg; rw [hdef, hD']; field_simp; ring
  rw [e1, e2, hdef]
  field_simp

/-- **Compressing the rung to the rest rung is the paper's near-BPS limit**: as `D → 2⁺`, `κ → 0` (`kap_cold`), `Ω → 1`
(`omg_cont`), and `κ/(1 − Ω) → ½`, so the compressed temperature `T/(1 − Ω) = κ/(2π(1 − Ω))` tends to `1/(4π)`: the limit
`T → 0`, `Ω → 1`, `T/(1 − Ω)` fixed of the Hawking–Page paper's eq. (69). -/
theorem compressed_rest : Tendsto (fun D => kap D / (1 - omg D)) (𝓝[>] 2) (𝓝 (1 / 2)) := by
  have hs : Tendsto (fun D : ℝ => Real.sqrt (D - 1)) (𝓝[>] 2) (𝓝 1) := by
    have hc : ContinuousAt (fun D : ℝ => Real.sqrt (D - 1)) 2 :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have h1 : Real.sqrt (2 - 1) = 1 := by norm_num
    simpa [h1] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hf : Tendsto (fun t : ℝ => (t + 1) / (t * (t ^ 2 + t + 2))) (𝓝 1) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t + 1) / (t * (t ^ 2 + t + 2))) 1 := by
      refine (continuousAt_id.add continuousAt_const).div
        (continuousAt_id.mul (((continuousAt_id.pow 2).add continuousAt_id).add continuousAt_const)) ?_
      norm_num
    convert hc.tendsto using 2
    norm_num
  refine (hf.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with D hD
  exact (compressed_ratio hD).symm

/-- **The compressed field on the ladder never reaches `φ`**: for `D > 2`, `κ(D)/(1 − Ω(D)) < ½`, so the compressed
Boltzmann factor of a mode at the BPS bound `ω = m`, `e^{−2πm(1 − Ω)/κ}`, is below `e^{−4πm}` (`≈ 3.5·10⁻⁶` per unit
charge). The golden decoupled sectors of the paper's table 3 sit at `x̃_H = φ⁻² ≈ 0.38`: the ladder's own compression does not
produce it. -/
theorem compressed_lt_half {D : ℝ} (hD : 2 < D) : kap D / (1 - omg D) < 1 / 2 := by
  rw [compressed_ratio hD]
  have ht := RH.HawkingPage.one_lt_sqrt hD
  set t := Real.sqrt (D - 1)
  have ht0 : 0 < t := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_pos ht0 ht0, mul_pos (mul_pos ht0 ht0) ht0]

/-- **Below the rest rung the compressed field runs through every value**: for `1 < D < 2`, with the outer horizon `½`
(`low_horizons`), `κ₊ = (2 − D)/D`, `Ω₊ = a/(r₊² + a²) = 2√(D − 1)/D`, and `κ₊/(1 − Ω₊) = (1 + t)/(1 − t) = −1/y_D`
(`t = √(D − 1)`, `y_D = RH.HawkingPage.yRung D < 0`). So the compressed Boltzmann factor at the BPS bound,
`e^{−2πm(1 − Ω₊)/κ₊}`, is `e^{−2πm|y_D|}`: it runs from `e^{−2πm}` at `1D` up to `1` at the rest rung. -/
theorem compressed_low {D : ℝ} (h1 : 1 < D) (h2 : D < 2) :
    (2 - D) / D / (1 - 2 * Real.sqrt (D - 1) / D) = (1 + Real.sqrt (D - 1)) / (1 - Real.sqrt (D - 1)) ∧
      (1 + Real.sqrt (D - 1)) / (1 - Real.sqrt (D - 1)) = -1 / RH.HawkingPage.yRung D := by
  obtain ⟨t, ht0, ht1, hs, hdef⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t := by
    refine ⟨_, Real.sqrt_pos.2 (by linarith), ?_, Real.sq_sqrt (by linarith), rfl⟩
    rw [Real.sqrt_lt' one_pos]; linarith
  have hD' : D = t ^ 2 + 1 := by linarith
  unfold RH.HawkingPage.yRung
  rw [hdef, hD']
  have a1 : 1 - t ≠ 0 := by linarith
  have a2 : t - 1 ≠ 0 := by linarith
  have a3 : t ^ 2 + 1 ≠ 0 := by positivity
  have a4 : 1 - 2 * t / (t ^ 2 + 1) = (1 - t) ^ 2 / (t ^ 2 + 1) := by field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [a4]
    have a5 : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 a1
    field_simp
    ring
  · field_simp
    ring

/-- **`φ` reached by going down**: at the lower golden rung `D = 1 + φ⁻²` the compressed ratio is `φ³`; and at the rung
`t = (π − log φ)/(π + log φ)` (`D ≈ 1.539`, where `|y_D| = (log φ)/π`) the compressed Boltzmann factor per unit charge is
`e^{−2π(1 − t)/(1 + t)} = φ⁻²`, the Hagedorn point of the paper's golden decoupled sectors. Above the rest rung it is never
reached (`compressed_lt_half`). -/
theorem compressed_golden :
    (1 + Real.goldenRatio⁻¹) / (1 - Real.goldenRatio⁻¹) = Real.goldenRatio ^ 3 ∧
      Real.exp (-(2 * Real.pi * (1 - (Real.pi - Real.log Real.goldenRatio) / (Real.pi + Real.log Real.goldenRatio)) /
        (1 + (Real.pi - Real.log Real.goldenRatio) / (Real.pi + Real.log Real.goldenRatio)))) =
        Real.goldenRatio⁻¹ ^ 2 ∧
      0 < (Real.pi - Real.log Real.goldenRatio) / (Real.pi + Real.log Real.goldenRatio) ∧
      (Real.pi - Real.log Real.goldenRatio) / (Real.pi + Real.log Real.goldenRatio) < 1 := by
  have hg := Real.goldenRatio_sq
  have hp := Real.goldenRatio_pos
  have hL : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hLpi : Real.log Real.goldenRatio < Real.pi := by
    have : Real.goldenRatio < 2 := by
      have := Real.goldenRatio_lt_two; linarith
    have h2 : Real.log Real.goldenRatio < Real.log 2 := Real.log_lt_log hp this
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith [Real.pi_gt_three]
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · generalize Real.goldenRatio = g at hg hp
    have hinv : g⁻¹ = g - 1 := by field_simp; nlinarith [hg]
    rw [hinv]
    have h2 : 1 - (g - 1) ≠ 0 := by nlinarith [hg]
    rw [div_eq_iff h2]
    nlinarith [hg]
  · have e : 2 * Real.pi * (1 - (Real.pi - Real.log Real.goldenRatio) / (Real.pi + Real.log Real.goldenRatio)) /
        (1 + (Real.pi - Real.log Real.goldenRatio) / (Real.pi + Real.log Real.goldenRatio)) =
        2 * Real.log Real.goldenRatio := by
      have hne : Real.pi + Real.log Real.goldenRatio ≠ 0 := by linarith
      field_simp
      ring
    rw [e, show -(2 * Real.log Real.goldenRatio) = Real.log (Real.goldenRatio⁻¹ ^ 2) by
      rw [Real.log_pow, Real.log_inv]; push_cast; ring, Real.exp_log (by positivity)]
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

/-- **`1D`: the field is off**: at `D = 1` the rung's hole has `a = 0`, outer horizon `½`, `κ₊ = 1` and `Ω₊ = 0`, so the
compressed ratio `κ₊/(1 − Ω₊)` is `1` and the compressed weight per unit charge is `e^{−2π}`. -/
theorem one_dim :
    Real.sqrt (1 - 1) / 2 = 0 ∧ RH.KerrComplexTime.rp (1 / 4) (Real.sqrt (1 - 1) / 2) = 1 / 2 ∧
      RH.KerrComplexTime.kp (1 / 4) (Real.sqrt (1 - 1) / 2) = 1 := by
  have h := low_horizons (D := 1) le_rfl (by norm_num)
  norm_num at h ⊢
  exact ⟨h.1, h.2.2⟩

/-- **`0D`: the compressed weight is a closed clock**: continuing `t = √(D − 1)` to `D = 0` gives `t = i`; there `y = i`
(`(t − 1)/(t + 1)`), the compressed ratio `(1 + t)/(1 − t) = −1/y` is `i`, a pure phase, and the compressed Boltzmann factor
of a mode of integer charge `m`, `e^{−2πm/(κ/(1 − Ω))}`, is `e^{2πim} = 1`. -/
theorem zero_dim (m : ℤ) :
    (Complex.I - 1) / (Complex.I + 1) = Complex.I ∧ (1 + Complex.I) / (1 - Complex.I) = Complex.I ∧
      -1 / Complex.I = Complex.I ∧ Complex.exp (-(2 * Real.pi * m) / Complex.I) = 1 := by
  have h1 : Complex.I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : 1 - Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff h1]; ring_nf; rw [Complex.I_sq]; ring
  · rw [div_eq_iff h2]; ring_nf; rw [Complex.I_sq]; ring
  · rw [div_eq_iff Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]
  · have e : -(2 * (Real.pi : ℂ) * m) / Complex.I = m * (2 * Real.pi * Complex.I) := by
      rw [div_eq_iff Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
    rw [e]
    exact Complex.exp_int_mul_two_pi_mul_I m

/-! ## Below `1D`: the compressed field on the unit circle is the bootstrap's eighth-turn -/

/-- The complex inverse temperature of the eighth-turn of phase space in the spinless modular bootstrap
(`literature/papers/2611.00174v1.pdf`, eq. 9.3): `β(τ) = (1 + iτ)/(τ + i)`. -/
noncomputable def eighthTurn (τ : ℝ) : ℂ := (1 + Complex.I * τ) / (τ + Complex.I)

/-- **Below `1D` the compressed field is the eighth-turn temperature**: for `D < 1` the touch is `t = iu` with
`u = √(1 − D)`, and the compressed ratio `(1 + t)/(1 − t)` of `compressed_low` continued there is `i · β(u)`. It has modulus
`1`; `1D` (`u = 0`) is `β = −i`, and `0D` (`u = 1`) is the paper's self-dual point `β = 1`, where the ratio is `i`
(`zero_dim`). -/
theorem below_one_eighthTurn (u : ℝ) :
    (1 + Complex.I * u) / (1 - Complex.I * u) = Complex.I * eighthTurn u ∧ ‖eighthTurn u‖ = 1 ∧
      eighthTurn 0 = -Complex.I ∧ eighthTurn 1 = 1 := by
  have h1 : (1 - Complex.I * u) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : ((u : ℂ) + Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  unfold eighthTurn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc', div_eq_div_iff h1 h2]
    linear_combination ((u : ℂ) + Complex.I * (u : ℂ) ^ 2) * Complex.I_sq
  · rw [norm_div]
    have hn : ‖(1 + Complex.I * u)‖ = ‖((u : ℂ) + Complex.I)‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      simp; ring_nf
    rw [hn, div_self (norm_ne_zero_iff.2 h2)]
  · simp
  · have h3 : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    push_cast
    rw [show (1 : ℂ) + Complex.I * 1 = 1 + Complex.I by ring, show (1 : ℂ) + Complex.I = (1 : ℂ) + Complex.I from rfl,
      div_self h3]

/-- **Crossing on the unit circle is a reality condition** (the bootstrap's "sum rule seen directly", section 9.1): if
`F(β) = β⁻¹ F(1/β)` for `β ≠ 0` and `F(β̄) = conj F(β)`, then for every `s` with `|s| = 1`, `s F(s²)` is real. With `s = β^{1/2}`
this is the paper's `β^{1/2} Ẑ(β)` real on `|β| = 1`, the fixed set of `S` followed by complex conjugation; it is the same
mechanism that makes `ξ` real on the critical line. -/
theorem crossing_real_on_circle {F : ℂ → ℂ} (hcross : ∀ β : ℂ, β ≠ 0 → F β = β⁻¹ * F β⁻¹)
    (hreal : ∀ β : ℂ, F ((starRingEnd ℂ) β) = (starRingEnd ℂ) (F β)) {s : ℂ} (hs : ‖s‖ = 1) :
    (starRingEnd ℂ) (s * F (s ^ 2)) = s * F (s ^ 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h, norm_zero] at hs; exact zero_ne_one hs
  have hconj : (starRingEnd ℂ) s = s⁻¹ := by
    have h := Complex.mul_conj s
    rw [Complex.normSq_eq_norm_sq, hs] at h
    have h' : s * (starRingEnd ℂ) s = 1 := by rw [h]; norm_num
    field_simp
    rw [mul_comm]; exact h'
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  rw [map_mul, ← hreal, map_pow, hconj]
  have hc := hcross (s ^ 2) hs2
  rw [hc, inv_pow]
  field_simp

/-! ## Why it goes to `½` -/

/-- **Past extremal the horizons go imaginary and their real part is pinned at `M`**: for real `M`, `a` with `a² > M²`, the
horizon equation `r² − 2Mr + a² = 0` has the roots `M ± iw`, `w = √(a² − M²) > 0`, both of real part `M`. On the ladder `M = D/4`
is the rung's corner line `σ` (`RH.KerrComplexTime.foldKerr_corner`), so at the rest rung (`M = ½`) the imaginary horizons
sit on `Re = ½` however large the spin. -/
theorem kerr_complex_horizons {M a : ℝ} (h : M ^ 2 < a ^ 2) :
    ((M : ℂ) + (Real.sqrt (a ^ 2 - M ^ 2) : ℂ) * Complex.I) ^ 2 -
        2 * M * ((M : ℂ) + (Real.sqrt (a ^ 2 - M ^ 2) : ℂ) * Complex.I) + (a : ℂ) ^ 2 = 0 ∧
      ((M : ℂ) - (Real.sqrt (a ^ 2 - M ^ 2) : ℂ) * Complex.I) ^ 2 -
        2 * M * ((M : ℂ) - (Real.sqrt (a ^ 2 - M ^ 2) : ℂ) * Complex.I) + (a : ℂ) ^ 2 = 0 ∧
      ((M : ℂ) + (Real.sqrt (a ^ 2 - M ^ 2) : ℂ) * Complex.I).re = M ∧
      ((M : ℂ) - (Real.sqrt (a ^ 2 - M ^ 2) : ℂ) * Complex.I).re = M ∧ 0 < Real.sqrt (a ^ 2 - M ^ 2) := by
  have hw : Real.sqrt (a ^ 2 - M ^ 2) ^ 2 = a ^ 2 - M ^ 2 := Real.sq_sqrt (by linarith)
  have hw' : ((Real.sqrt (a ^ 2 - M ^ 2) : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 - (M : ℂ) ^ 2 := by exact_mod_cast hw
  refine ⟨?_, ?_, by simp, by simp, Real.sqrt_pos.2 (by linarith)⟩
  · linear_combination (Complex.I ^ 2) * hw' + ((a : ℂ) ^ 2 - (M : ℂ) ^ 2) * Complex.I_sq
  · linear_combination (Complex.I ^ 2) * hw' + ((a : ℂ) ^ 2 - (M : ℂ) ^ 2) * Complex.I_sq

/-- **A zero on the line is the rest rung's hole spun past extremal**: `ρ = ½ + iγ` and `1 − ρ` are the horizons of the hole of
mass `M = ½` (the rest rung) with spin `a² = ρ(1 − ρ) = ¼ + γ²` (`RH.Bootstrap.Midpoint.pair_horizon`), which exceeds the
extremal `M² = ¼` exactly when `γ ≠ 0`. The zero's height `γ` is the spin beyond extremal. -/
theorem zero_rest_hole (γ : ℝ) :
    ((1 / 2 : ℂ) + γ * Complex.I) ^ 2 - 2 * (1 / 2) * ((1 / 2 : ℂ) + γ * Complex.I) + ((1 / 4 + γ ^ 2 : ℝ) : ℂ) = 0 ∧
      (1 - ((1 / 2 : ℂ) + γ * Complex.I)) ^ 2 - 2 * (1 / 2) * (1 - ((1 / 2 : ℂ) + γ * Complex.I)) +
        ((1 / 4 + γ ^ 2 : ℝ) : ℂ) = 0 ∧
      ((1 / 2 : ℂ) + γ * Complex.I) * (1 - ((1 / 2 : ℂ) + γ * Complex.I)) = ((1 / 4 + γ ^ 2 : ℝ) : ℂ) ∧
      ((1 / 2 : ℝ) ^ 2 < 1 / 4 + γ ^ 2 ↔ γ ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast; linear_combination (γ ^ 2 : ℂ) * Complex.I_sq
  · push_cast; linear_combination (γ ^ 2 : ℂ) * Complex.I_sq
  · push_cast; linear_combination (-(γ ^ 2 : ℂ)) * Complex.I_sq
  · constructor
    · intro h hg; subst hg; norm_num at h
    · intro hg; have := pow_pos (abs_pos.2 hg) 2; rw [sq_abs] at this; norm_num; linarith

/-- **Two mirror clocks cancel only on `½`**: for `x > 1`, if `x^ρ + x^{1−ρ} = 0` then `Re ρ = ½` (their sizes `x^{Re ρ}` and
`x^{1 − Re ρ}` must agree). The exponent version `ℓ^ρ + ℓ^{1−ρ}` of a Hecke eigenvalue vanishes only with its exponent on the
line. -/
theorem mirror_cancel_half {x : ℝ} (hx : 1 < x) {ρ : ℂ} (h : (x : ℂ) ^ ρ + (x : ℂ) ^ (1 - ρ) = 0) :
    ρ.re = 1 / 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : (x : ℂ) ^ ρ = -((x : ℂ) ^ (1 - ρ)) := by linear_combination h
  have hn := congrArg norm h1
  rw [norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0] at hn
  have hre : (1 - ρ).re = 1 - ρ.re := by simp
  rw [hre] at hn
  have hl := congrArg Real.log hn
  rw [Real.log_rpow hx0, Real.log_rpow hx0] at hl
  have hL : 0 < Real.log x := Real.log_pos hx
  have : ρ.re = 1 - ρ.re := mul_right_cancel₀ hL.ne' hl
  linarith

/-- **On the line the pair is a real wave**: `x^{½+iγ} + x^{½−iγ} = 2√x cos(γ log x)` for `x > 0`; with the free part of the
exponent imaginary the two clocks are conjugate, and the pair vanishes where the cosine does. -/
theorem mirror_on_line {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    (x : ℂ) ^ ((1 / 2 : ℂ) + γ * Complex.I) + (x : ℂ) ^ ((1 / 2 : ℂ) - γ * Complex.I) =
      ((2 * Real.sqrt x * Real.cos (γ * Real.log x) : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx', Complex.cpow_def_of_ne_zero hx', ← Complex.ofReal_log hx.le]
  have hs : ((Real.sqrt x : ℝ) : ℂ) = Complex.exp ((Real.log x : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; push_cast; ring_nf
  push_cast
  rw [hs, Complex.cos]
  rw [show (Real.log x : ℂ) * (1 / 2 + γ * Complex.I) = (Real.log x : ℂ) * (1 / 2) + (γ * Real.log x : ℂ) * Complex.I by ring,
    show (Real.log x : ℂ) * (1 / 2 - γ * Complex.I) =
      (Real.log x : ℂ) * (1 / 2) + -((γ * Real.log x : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_add]
  ring_nf

end RH.HawkingRungs
