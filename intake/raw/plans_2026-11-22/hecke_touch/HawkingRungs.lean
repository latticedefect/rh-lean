import ErgoTemp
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

end RH.HawkingRungs
