import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# `BalanceLimit` — the λ₁ weld's exact ingredients

Formalizes the exact algebra and the one real integral behind `proof.md`'s
"THE λ₁ WELD — THE PENCIL CLOSES EXACTLY" (2026-07-02): on the truncated pole
leg `g_L = e^{−w/2}·1_{[−L/2,L/2]}`, the window Weil form's four renormalized
lines have classical limits — pole → 2L, comb → 2L − 2γ − 2 (Mertens), thermal
→ −γ − ln π, tower → −2 ln 2 — summing to the classical constant
`Σ_ρ 1/(ρ(1−ρ)) = 2 + γ − ln 4π = 2λ₁` (receipt: script 114, seven-point
convergence to 0.0461914180).

This file proves the pieces that are pure real analysis/algebra:

* `tower_kernel_simplify` —
  `(e^{−2u} − e^{−u})/(1 − e^{−2u}) = −e^{−u}/(1+e^{−u})`.
* `tower_integral` — `∫_{(0,∞)} (e^{−2u} − e^{−u})/(1−e^{−2u}) du = −ln 2`
  (antiderivative `ln(1 + e^{−u})`; the "tower → −2ln2" line is twice this).
* `pole_renorm` — `4L·sinh(L/2)/e^{L/2} = 2L(1 − e^{−L})` (the "pole → 2L" line's
  exact finite-L form).
* `balance_constant` — the four-line sum equals `2 + g − ln(4π)` for ALL real
  `L, g` (pure algebra; the meaning of `g` is Euler–Mascheroni, but the identity
  is unconditional).
* `gaussian_pair_norm_sq` — `|∫_{−L/2}^{L/2} e^{(iτ−1/2)w} dw|² · (1/4 + τ²)
  = e^{L/2} + e^{−L/2} − 2cos(τL)` (the dominated-convergence ingredient for the
  zero side; receipt 114's closed form).

Statements are fixed by the ledger entry; fillers may not alter them
(keep-the-sorry rule: an honest `sorry` with a named gap beats a weakened
statement).
-/

namespace ClassicalRH.Confluence.BalanceLimit

open Real

/-- Kernel simplification: for `u > 0`,
`(e^{−2u} − e^{−u})/(1 − e^{−2u}) = −(e^{−u}/(1 + e^{−u}))`.
(Factor `e^{−2u} − e^{−u} = −e^{−u}(1−e^{−u})` and
`1 − e^{−2u} = (1−e^{−u})(1+e^{−u})`; `1 − e^{−u} ≠ 0` since `u ≠ 0`.) -/
theorem tower_kernel_simplify (u : ℝ) (hu : 0 < u) :
    (Real.exp (-2 * u) - Real.exp (-u)) / (1 - Real.exp (-2 * u)) =
      -(Real.exp (-u) / (1 + Real.exp (-u))) := by
  have h1 : Real.exp (-2 * u) = Real.exp (-u) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 : (1 : ℝ) - Real.exp (-u) ≠ 0 := sub_ne_zero.mpr (ne_of_gt h2)
  have h5 : (1 : ℝ) + Real.exp (-u) ≠ 0 := by positivity
  have h4 : (1 : ℝ) - Real.exp (-u) ^ 2 ≠ 0 := by nlinarith [Real.exp_pos (-u)]
  rw [h1]
  field_simp
  ring

/-- The tower integral: `∫_{(0,∞)} (e^{−2u} − e^{−u})/(1−e^{−2u}) du = −ln 2`.
(Via `tower_kernel_simplify`, the integrand is `−e^{−u}/(1+e^{−u})`, whose
antiderivative is `ln(1 + e^{−u})`; limits `ln 2` at `0`, `0` at `∞`.
The ledger's "tower → −2 ln 2" line is twice this integral.) -/
theorem tower_integral :
    ∫ u in Set.Ioi (0 : ℝ),
      (Real.exp (-2 * u) - Real.exp (-u)) / (1 - Real.exp (-2 * u)) =
      -Real.log 2 := by
  have heq : Set.EqOn
      (fun u : ℝ => (Real.exp (-2 * u) - Real.exp (-u)) / (1 - Real.exp (-2 * u)))
      (fun u : ℝ => -(Real.exp (-u) / (1 + Real.exp (-u)))) (Set.Ioi (0 : ℝ)) :=
    fun u hu => tower_kernel_simplify u hu
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq]
  set f : ℝ → ℝ := fun u => Real.log (1 + Real.exp (-u)) with hf_def
  set f' : ℝ → ℝ := fun u => -(Real.exp (-u) / (1 + Real.exp (-u))) with hf'_def
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x) * (-1)) x := h1.exp
    have h3 : HasDerivAt (fun u : ℝ => 1 + Real.exp (-u)) (Real.exp (-x) * (-1)) x :=
      h2.const_add 1
    have h4 : (1 : ℝ) + Real.exp (-x) ≠ 0 := by positivity
    have h5 := h3.log h4
    simpa [f, f', neg_div, mul_neg, mul_one] using h5
  have hcont : ContinuousWithinAt f (Set.Ici 0) 0 :=
    (hderiv 0).continuousAt.continuousWithinAt
  have hcontf' : Continuous f' := by
    apply Continuous.neg
    apply Continuous.div (Real.continuous_exp.comp continuous_neg)
      (by fun_prop) (fun x => by positivity)
  have hbound : MeasureTheory.IntegrableOn f' (Set.Ioi (0 : ℝ)) := by
    apply MeasureTheory.Integrable.mono' (integrableOn_exp_neg_Ioi 0)
      hcontf'.aestronglyMeasurable
    filter_upwards with u
    have hnn : (0 : ℝ) ≤ Real.exp (-u) / (1 + Real.exp (-u)) :=
      div_nonneg (Real.exp_pos _).le (by positivity)
    rw [hf'_def, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-u)]
  have htend1 : Filter.Tendsto (fun u : ℝ => 1 + Real.exp (-u)) Filter.atTop (nhds 1) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1
  have htendsto : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have := htend1.log (by norm_num : (1 : ℝ) ≠ 0)
    simpa [f, Real.log_one] using this
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
      (fun x _ => hderiv x) hbound htendsto
  norm_num [f] at hres
  exact hres

/-- Pole renormalization: `4L·sinh(L/2)/e^{L/2} = 2L(1 − e^{−L})` for all real `L`.
(`sinh x = (e^x − e^{−x})/2`; divide through by `e^{L/2}`.) -/
theorem pole_renorm (L : ℝ) :
    4 * L * Real.sinh (L / 2) / Real.exp (L / 2) =
      2 * L * (1 - Real.exp (-L)) := by
  rw [Real.sinh_eq]
  have he : Real.exp (L / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hL : Real.exp (-L) = Real.exp (-(L / 2)) / Real.exp (L / 2) := by
    rw [← Real.exp_sub]; ring_nf
  rw [hL]
  field_simp
  ring

/-- The balance constant: the four renormalized balance-sheet lines sum to the
classical constant, as an identity in `L` and `g`:
`2L − (2L − 2g − 2) + (−g − ln π) + (−2 ln 2) = 2 + g − ln(4π)`.
(Needs `ln(4π) = 2 ln 2 + ln π`, i.e. `Real.log_mul` and `log 4 = 2 log 2`;
both `(4:ℝ) ≠ 0` and `π ≠ 0`.) With `g` = Euler–Mascheroni this is the ledger's
line-by-line identity behind `B = 2 + γ − ln 4π = 2λ₁`. -/
theorem balance_constant (L g : ℝ) :
    (2 * L) - (2 * L - 2 * g - 2) + (-g - Real.log Real.pi) +
      (-2 * Real.log 2) = 2 + g - Real.log (4 * Real.pi) := by
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog4pi : Real.log (4 * Real.pi) = Real.log 4 + Real.log Real.pi :=
    Real.log_mul h4 hpi
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog4pi, hlog4]
  ring

/-- The zero-side closed form (receipt 114): for real `τ, L`,
`‖∫_{−L/2}^{L/2} e^{(iτ−1/2)w} dw‖² · (1/4 + τ²) =
  e^{L/2} + e^{−L/2} − 2cos(τL)`.
(The integral is `(e^{cL/2} − e^{−cL/2})/c` with `c = iτ − 1/2 ≠ 0`;
`‖c‖² = 1/4 + τ²`; expand the numerator's norm.) -/
theorem gaussian_pair_norm_sq (τ L : ℝ) :
    ‖(∫ w in (-(L / 2))..(L / 2),
        Complex.exp ((Complex.I * τ - 1 / 2) * w))‖ ^ 2 * (1 / 4 + τ ^ 2) =
      Real.exp (L / 2) + Real.exp (-(L / 2)) - 2 * Real.cos (τ * L) := by
  set c : ℂ := Complex.I * (τ : ℂ) - 1 / 2 with hc_def
  have hc_re : c.re = -(1 / 2) := by simp [hc_def]
  have hc_im : c.im = τ := by simp [hc_def]
  have hc_ne : c ≠ 0 := by
    intro h
    rw [h] at hc_re
    norm_num at hc_re
  rw [integral_exp_mul_complex hc_ne]
  have hpos : (1 / 4 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  have hcnormsq : ‖c‖ ^ 2 = 1 / 4 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hc_re, hc_im]; ring
  rw [norm_div, div_pow, hcnormsq, div_mul_cancel₀ _ hpos]
  set z : ℂ := c * ((L / 2 : ℝ) : ℂ) with hz_def
  have hcast : ((-(L / 2) : ℝ) : ℂ) = -((L / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, mul_neg, ← hz_def]
  have hzre : z.re = -(L / 4) := by
    rw [hz_def, Complex.mul_re, hc_re, hc_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hzim : z.im = τ * (L / 2) := by
    rw [hz_def, Complex.mul_im, hc_re, hc_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im,
    Complex.neg_re, Complex.neg_im, hzre, hzim, Real.cos_neg, Real.sin_neg, neg_neg]
  have h1 : Real.sin (τ * (L / 2)) ^ 2 + Real.cos (τ * (L / 2)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have h2 : Real.cos (τ * L) =
      Real.cos (τ * (L / 2)) ^ 2 - Real.sin (τ * (L / 2)) ^ 2 := by
    have hh := Real.cos_two_mul' (τ * (L / 2))
    rwa [show 2 * (τ * (L / 2)) = τ * L by ring] at hh
  have h3 : Real.exp (-(L / 4)) ^ 2 = Real.exp (-(L / 2)) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h4 : Real.exp (L / 4) ^ 2 = Real.exp (L / 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h5 : Real.exp (-(L / 4)) * Real.exp (L / 4) = 1 := by
    rw [← Real.exp_add, show -(L / 4) + L / 4 = 0 by ring, Real.exp_zero]
  linear_combination
    (Real.exp (-(L / 4)) ^ 2 + Real.exp (L / 4) ^ 2) * h1 +
      2 * Real.exp (-(L / 4)) * Real.exp (L / 4) * h2 + h3 + h4 -
      2 * Real.cos (τ * L) * h5

end ClassicalRH.Confluence.BalanceLimit
