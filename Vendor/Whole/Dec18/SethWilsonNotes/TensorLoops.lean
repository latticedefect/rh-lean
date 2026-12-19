import Vendor.Whole.Dec18.SethWilsonNotes.BrandtLoops
import Vendor.Whole.Dec14.TensorPhysics.TensorPhysics

/-!
# The Wilson string on the tensor geometry: bands, scales and rungs

The joins of `RH.BrandtLoops` need of a Hecke matrix only its Ramanujan bound `|λ| ≤ 2√q`. Here they are stated on the
tensor geometry of `RH.TensorPhysics` and OpenAI's ERH objects (`Primes.Band`, `Primes.Scale`, the Kerr rungs of
`RH.OpenAIERH.Tensor`), with no graph.

* **The bridge ratio is a ratio of horizons.** At the bridge coupling `β*(q)` the fundamental Wilson ratio is
  `sech η`, `η = ½ log q` (`wilson_one_couplingStar`). At the rung `q + 1` it is the geometric over the arithmetic mean
  of the two Kerr horizons, `2√(r₊r₋)/(r₊ + r₋)` (`wilson_one_horizons`).
* **The band sets the tension.** For a fundamental band `B` for `q` (log-length `2η`),
  `σ₁(β*(q)) = log cosh(logLength B / 2)` (`tension_band`).
* **Up the ladder.** At the scale `qᵐ` the bridge ratio is `sech(mη)` (`wilson_one_pow_scale`), at most the `m`-th power
  of the ratio at `q` (`wilson_scale_le_pow`). So the tension is superadditive in rungs,
  `m σ₁(β*(q)) ≤ σ₁(β*(qᵐ))` (`tension_scale_ge`).
* **A cycle of length `m` is one plaquette at the scale `qᵐ`.** For every Ramanujan mode at `q`, Ihara's cycle weight
  at length `m` is at most the fundamental Wilson ratio at the bridge coupling of `qᵐ`, relative to the vacuum
  (`ihara_cusp_le_scale`). On OpenAI's regular scale `m = q^u` this reads: the weight at length `u` is at most one
  plaquette at `β*(m)` (`ihara_cusp_le_scale_wilson`). Every scale has `q > 1` and `u ≥ 1` (`Scale.one_lt_q`,
  `Scale.one_le_u`).

On the proof path: these state the class–gauge bridge's Wilson side (`RH.WilsonLoops`, `RH.WilsonEdgeODE`) and the
per-mode Ihara weights (`RH.BrandtLoops`) on the boost, band, scale and rung objects of `RH.TensorPhysics`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TensorLoops

open Real RH.BoostRotation RH.ClassGaugeBridge RH.WilsonHecke RH.WilsonEdgeODE RH.WilsonLoops RH.BrandtLoops
open RH.OpenAIERH.Tensor (kerrRp kerrRm rungMass rungSpin rung_horizons)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-! ## The bridge ratio and the horizons -/

/-- **The fundamental Wilson ratio at the bridge coupling is `sech η`**. -/
theorem wilson_one_couplingStar {q : ℝ} (hq : 1 < q) : decayRatio 1 (couplingStar q) = 1 / cosh (rapidity q) :=
  (couplingStar_spec hq).2

/-- **At the rung `q + 1` it is the geometric over the arithmetic mean of the horizons**: `2√(r₊r₋)/(r₊ + r₋)`. -/
theorem wilson_one_horizons {q : ℝ} (hq : 1 < q) :
    decayRatio 1 (couplingStar q) =
      2 * √(kerrRp (rungMass (q + 1)) (rungSpin (q + 1)) * kerrRm (rungMass (q + 1)) (rungSpin (q + 1))) /
        (kerrRp (rungMass (q + 1)) (rungSpin (q + 1)) + kerrRm (rungMass (q + 1)) (rungSpin (q + 1))) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨h1, h2⟩ := rung_horizons (D := q + 1) (by linarith)
  rw [h1, h2, wilson_one_couplingStar hq, sech_rapidity hq0]
  have hs : √((q + 1 - 1) / 2 * (1 / 2)) = √q / 2 := by
    rw [show (q + 1 - 1) / 2 * (1 / 2) = (√q / 2) ^ 2 by rw [div_pow, sq_sqrt hq0.le]; ring]
    exact sqrt_sq (by positivity)
  rw [hs]
  have hq1 : q + 1 ≠ 0 := by linarith
  have hq2 : (q + 1 - 1) / 2 + 1 / 2 = (q + 1) / 2 := by ring
  rw [hq2]
  field_simp

/-- **The band sets the tension**: for a fundamental band for `q`, `σ₁(β*(q)) = log cosh(logLength / 2)`. -/
theorem tension_band {B : Band} {q : ℝ} (hB : B.Fundamental q) (hq : 1 < q) :
    tension 1 (couplingStar q) = Real.log (cosh (B.logLength / 2)) := by
  rw [RH.TensorPhysics.band_logLength hB, show 2 * rapidity q / 2 = rapidity q by ring, tension_one_couplingStar hq,
    cosh_rapidity (by linarith)]

/-! ## Up the ladder -/

/-- **At the scale `qᵐ` the bridge ratio is `sech(mη)`**. -/
theorem wilson_one_pow_scale {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) :
    decayRatio 1 (couplingStar (q ^ m)) = 1 / cosh (m * rapidity q) := by
  rw [wilson_one_couplingStar (one_lt_pow₀ hq (by omega)), rapidity_pow]

/-- **The scale's ratio is at most the `m`-th power of the ratio at `q`**. -/
theorem wilson_scale_le_pow {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) :
    decayRatio 1 (couplingStar (q ^ m)) ≤ decayRatio 1 (couplingStar q) ^ m := by
  rw [wilson_one_pow_scale hq hm, wilson_one_couplingStar hq, div_pow, one_pow]
  exact one_div_le_one_div_of_le (pow_pos (cosh_pos _) m) (cosh_pow_le (rapidity_pos hq).le m)

/-- **The tension is superadditive in rungs**: `m σ₁(β*(q)) ≤ σ₁(β*(qᵐ))`. -/
theorem tension_scale_ge {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * tension 1 (couplingStar q) ≤ tension 1 (couplingStar (q ^ m)) := by
  unfold tension
  have hpos : 0 < decayRatio 1 (couplingStar (q ^ m)) := by
    rw [wilson_one_pow_scale hq hm]; exact one_div_pos.2 (cosh_pos _)
  have h := Real.log_le_log hpos (wilson_scale_le_pow hq hm)
  rw [Real.log_pow] at h
  linarith

/-- **A cycle of length `m` is one plaquette at the scale `qᵐ`**: for every Ramanujan mode at `q`,
`|p_m(λ)|/p_m(q + 1) ≤ W₁(β*(qᵐ))`. -/
theorem ihara_cusp_le_scale {q lam : ℝ} (hq : 1 < q) (hlam : |lam| ≤ 2 * √q) {m : ℕ} (hm : 1 ≤ m) :
    |ihPow q lam m| / ihPow q (q + 1) m ≤ decayRatio 1 (couplingStar (q ^ m)) := by
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q ^ m := pow_pos hq0 m
  have hsq : √(q ^ m) = √q ^ m := by
    rw [show q ^ m = (√q ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, sq_sqrt hq0.le]]
    exact sqrt_sq (by positivity)
  rw [ihPow_vacuum, wilson_one_couplingStar (one_lt_pow₀ hq (by omega)), sech_rapidity hqm, hsq]
  exact div_le_div_of_nonneg_right (abs_ihPow_le hq0 hlam m) (by positivity)

/-! ## On OpenAI's regular scales -/

theorem Scale.one_lt_m {q : ℕ} {P : ScaleParams} (s : Scale q P) : 1 < s.m :=
  lt_of_lt_of_le (by have := s.b_ge; omega) s.b_le_m

theorem Scale.one_lt_q {q : ℕ} {P : ScaleParams} (s : Scale q P) : 1 < q := by
  by_contra h
  push Not at h
  have hm := Scale.one_lt_m s
  rw [s.m_pow] at hm
  interval_cases q
  · rcases Nat.eq_zero_or_pos s.u with hu | hu
    · rw [hu] at hm; simp at hm
    · rw [zero_pow hu.ne'] at hm; omega
  · simp at hm

theorem Scale.one_le_u {q : ℕ} {P : ScaleParams} (s : Scale q P) : 1 ≤ s.u := by
  by_contra h
  push Not at h
  have hm := Scale.one_lt_m s
  rw [s.m_pow, show s.u = 0 by omega, pow_zero] at hm
  omega

/-- **On a regular scale `m = q^u`**: for every Ramanujan mode at `q`, the cycle weight at length `u` is at most one
plaquette at the bridge coupling of `m`. -/
theorem ihara_cusp_le_scale_wilson {q : ℕ} {P : ScaleParams} (s : Scale q P) {lam : ℝ}
    (hlam : |lam| ≤ 2 * √(q : ℝ)) :
    |ihPow q lam s.u| / ihPow q (q + 1) s.u ≤ decayRatio 1 (couplingStar s.m) := by
  have h := ihara_cusp_le_scale (q := (q : ℝ)) (by exact_mod_cast Scale.one_lt_q s) hlam (Scale.one_le_u s)
  rwa [show (q : ℝ) ^ s.u = (s.m : ℝ) by rw [s.m_pow]; push_cast; rfl] at h

/-- **The scale's tension is `log cosh(uη)`**, `u` rungs up. -/
theorem tension_scale {q : ℕ} {P : ScaleParams} (s : Scale q P) :
    tension 1 (couplingStar s.m) = Real.log (cosh (s.u * rapidity q)) := by
  have hm : (1 : ℝ) < s.m := by exact_mod_cast Scale.one_lt_m s
  rw [tension_one_couplingStar hm, ← RH.TensorPhysics.scale_rapidity s, cosh_rapidity (by linarith)]

end RH.TensorLoops
