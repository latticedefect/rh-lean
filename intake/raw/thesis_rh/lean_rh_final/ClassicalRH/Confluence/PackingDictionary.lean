import ClassicalRH.PackingTheory
import ClassicalRH.Confluence.CombBridge

/-!
# `PackingDictionary` — the four-layer packing ↔ multiplicative dictionary

The sphere-packing proof and the framework's multiplicative (Weil/comb)
side are, layer by layer, the SAME objects in two languages. This module
states that correspondence as four NAMED Lean facts, each re-exporting (or
welding to) a `SpherePacking` package theorem now in scope through
`ClassicalRH.PackingTheory`. Zero new proof content — the value is the
dictionary compiling in one place, every entry pointing at the package's
own load-bearing lemma.

The four layers:

1. **Transform** — the S-transform of the perfect square. `φ₀ = F/Δ` with
   `F = (E₂E₄ − E₆)²`: applying the modular `S` completes the square again
   with the root shifted along `E₄ = Θ_{E₈}` by the anomaly `{12, 36} =
   {Z_A, Z_A²/4}` (the two subtracted terms of `φ₀_S_transform`).
2. **Positivity** — the σ-line weld: the `σ₁` in the package's Eisenstein
   `E₂` q-expansion is literally `ArithmeticFunction.sigma 1`, the same
   Mathlib symbol carrying `CombBridge.vonMangoldt_mul_sigma_one`.
3. **Control** — the leg-flip bound: the package's modular-rewrite bound on
   `Ioc (0,1)`, paired to the Fricke window reflection `R : u ↦ x/u`.
4. **Convergence** — the endpoint integrability of the `z₁`-line kernel,
   paired to the archimedean `u → 0` endpoint of the Weil form's kernel.

Statements are the package's verbatim; any name adjusted to this pinned
revision is reported in the ledger. Fillers may not alter them.
-/

namespace ClassicalRH.Confluence.PackingDictionary

open Complex UpperHalfPlane ArithmeticFunction
open scoped Real ArithmeticFunction.sigma

/-! ## Layer 1 — Transform: the perfect square's S-transform -/

/-- **The packing anomaly transform** (re-export of `φ₀_S_transform`,
Blueprint Lemma 7.2). `φ₀ = (E₂E₄ − E₆)²/Δ` is the perfect square of the
packing side; the modular `S`-transform `z ↦ −1/z` completes the square
again, shifting the root along `E₄ = Θ_{E₈}` by the two anomaly
coefficients `{12, 36} = {Z_A, Z_A²/4}` (`Z_A = 12`) that appear as the
subtracted `φ₂'`, `φ₄'` terms. -/
alias packing_anomaly_transform := φ₀_S_transform

/-! ## Layer 2 — Positivity: the σ-line weld -/

/-- **The σ-line weld**: the packing side and the multiplicative side meet
on ONE Mathlib symbol, `ArithmeticFunction.sigma 1`. The first conjunct is
the package's `E₂` q-expansion `E₂(z) = 1 − 24 Σ σ₁(n) qⁿ`
(`E₂_eq_sigma_qexp`, the Eisenstein positivity input); the second is the
Confluence comb identity `Λ ∗ σ₁ = log ∗ id`
(`CombBridge.vonMangoldt_mul_sigma_one`). The SAME `σ 1` appears in both —
the packing proof's Eisenstein σ₁ IS the crystal's row-sum function. -/
theorem sigma_line_weld :
    (∀ z : UpperHalfPlane,
        E₂ z = 1 - 24 * ∑' n : ℕ+,
          (σ 1 n : ℂ) * cexp (2 * π * Complex.I * (n : ℂ) * (z : ℂ)))
      ∧ ((Λ : ArithmeticFunction ℝ) * ↑(σ 1) =
          (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(ArithmeticFunction.pow 1)) :=
  ⟨E₂_eq_sigma_qexp,
    ClassicalRH.Confluence.CombBridge.vonMangoldt_mul_sigma_one⟩

/-! ## Layer 3 — Control: the leg-flip bound -/

/-- **The control leg-flip bound** (re-export of
`MagicFunction.norm_modular_rewrite_Ioc_exp_bound`). The package's
pointwise bound on `Ioc (0,1)` for a modular rewrite with exponential
decay input — the `u ↦ 1/u` reflection turning `ψ` at large argument into
`ψ` at small argument — is the Fricke window reflection `R : u ↦ x/u` of
the multiplicative side: the leg that flips across the window. -/
alias control_leg_flip_bound := MagicFunction.norm_modular_rewrite_Ioc_exp_bound

/-! ## Layer 4 — Convergence: the archimedean endpoint -/

/-- **The archimedean endpoint** (re-export of
`MagicFunction.integrable_norm_ψT'_z₁line_mul_one_div_pow_add_two`). The
package's endpoint-integrability lemma for the `z₁`-line kernel
`t ↦ ‖ψT'(z₁line t)‖ · (1/t)^{k+2}` on `μIoc01`, controlled by
`exp(−π/t)·t^k`, is the archimedean `u → 0` endpoint of the Weil form's
kernel: the place where the contour meets the cusp and convergence must be
paid. -/
alias convergence_archimedean_endpoint :=
  MagicFunction.integrable_norm_ψT'_z₁line_mul_one_div_pow_add_two

end ClassicalRH.Confluence.PackingDictionary
