import SpherePacking.Integration.InvChangeOfVariables
import SpherePacking.ModularForms.CSqrt

/-!
# `WeightShiftAlgebra` — the `t ↦ 1/t` substitution and the `24 ↔ 12` branch bridge

Wraps two package developments used together in Mellin-adjacent weight-shift arguments:

* `SpherePacking.Integration.InvChangeOfVariables` — the substitution `t ↦ 1/t` on `Ioc (0,1]`,
  its Jacobian, and the resulting rewrite of `∫_{Ici 1}` as `∫_{Ioc (0,1]}` with the `|deriv|`
  weight; together with the pure algebra identity `exp(-πr/(1/t)) = exp(-πrt)` and the
  weight-shift power identity `(1/t²)·(1/t)^{-k} = t^{k-2}` (the `t^{k-2}` normalization that
  appears after a weight-`k` Mellin substitution).
* `SpherePacking.ModularForms.CSqrt` — the complex square root `csqrt z = exp(log z / 2)`, its
  power identity `(csqrt z)^24 = z^12` (the `24 ↔ 12` branch bridge between the eta-product and
  theta-function conventions), and its special value at `I`.

Statements are wrappers over package theorems; fillers adjust name resolution only, reported
verbatim.
-/

namespace ClassicalRH.Confluence.WeightShiftAlgebra

open Set

/-- **The exponential normalization under `t ↦ 1/t`**: `exp(-πr/(1/t)) = exp(-πrt)` (package
`SpherePacking.Integration.InvChangeOfVariables.cexp_neg_pi_mul_div_one_div`). -/
theorem cexp_neg_pi_mul_div_one_div (r t : ℝ) :
    Complex.exp (-Real.pi * r / (1 / t)) = Complex.exp (-Real.pi * r * t) :=
  SpherePacking.Integration.InvChangeOfVariables.cexp_neg_pi_mul_div_one_div r t

/-- **The weight-shift power identity**: `(1/t²)·(1/t)^{-k} = t^{k-2}` for `2 ≤ k`, `t ≠ 0`
(package `SpherePacking.Integration.InvChangeOfVariables.one_div_pow_two_mul_one_div_zpow`). -/
theorem one_div_pow_two_mul_one_div_zpow (k : ℕ) (t : ℝ) (hk : 2 ≤ k) (ht : t ≠ 0) :
    (1 / t ^ 2) * ((1 / t : ℝ) ^ (-(k : ℤ))) = t ^ (k - 2) :=
  SpherePacking.Integration.InvChangeOfVariables.one_div_pow_two_mul_one_div_zpow k t hk ht

/-- **The image of `t ↦ 1/t` on `Ioc (0,1]` is `Ici 1`** (package
`SpherePacking.Integration.InvChangeOfVariables.Ici_one_eq_image_inv_Ioc`). -/
theorem Ici_one_eq_image_inv_Ioc :
    Ici (1 : ℝ) = (fun t : ℝ => 1 / t) '' (Ioc (0 : ℝ) (1 : ℝ)) :=
  SpherePacking.Integration.InvChangeOfVariables.Ici_one_eq_image_inv_Ioc

/-- **The `t ↦ 1/t` change-of-variables formula**, `Ici 1` back to `Ioc (0,1]` with the Jacobian
weight `|(-1/t²)|` (package
`SpherePacking.Integration.InvChangeOfVariables.integral_Ici_one_eq_integral_abs_deriv_smul`). -/
theorem integral_Ici_one_eq_integral_abs_deriv_smul (g : ℝ → ℂ) :
    ∫ s in Ici (1 : ℝ), g s = ∫ t in Ioc (0 : ℝ) 1, |(-1 / t ^ 2)| • g (1 / t) :=
  SpherePacking.Integration.InvChangeOfVariables.integral_Ici_one_eq_integral_abs_deriv_smul g

/-- **The `24 ↔ 12` branch bridge**: `(csqrt z)^24 = z^12` for `z ≠ 0` (package
`csqrt_pow_24`). -/
theorem csqrt_pow_24 (z : ℂ) (hz : z ≠ 0) : (csqrt z) ^ 24 = z ^ 12 :=
  _root_.csqrt_pow_24 z hz

/-- **The special value `(csqrt I)^24 = 1`** (package `csqrt_I`). -/
theorem csqrt_I : (csqrt Complex.I) ^ 24 = 1 :=
  _root_.csqrt_I

end ClassicalRH.Confluence.WeightShiftAlgebra
