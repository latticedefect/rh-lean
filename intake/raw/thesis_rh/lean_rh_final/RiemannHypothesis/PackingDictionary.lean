import SpherePacking.ModularForms.PhiTransform
import SpherePacking.ModularForms.FG.Positivity
import SpherePacking.MagicFunction.PsiTPrimeZ1
import SpherePacking.MagicFunction.PsiTPrimeZ1Integrability
import RiemannHypothesis.CombBridge

/-! # `PackingDictionary` — the four-layer packing ↔ multiplicative dictionary -/

namespace RiemannHypothesis.PackingDictionary

open Complex UpperHalfPlane ArithmeticFunction
open scoped Real ArithmeticFunction.sigma

/-- Layer 1 — the packing anomaly transform (re-export of φ₀_S_transform). -/
alias packing_anomaly_transform := φ₀_S_transform

/-- Layer 2 — **the σ-line weld**: the packing's Eisenstein σ₁ and the comb's
σ₁ are ONE Mathlib symbol; E₂'s q-expansion and Λ∗σ₁ = log∗id in one
conjunction. -/
theorem sigma_line_weld :
    (∀ z : UpperHalfPlane,
        E₂ z = 1 - 24 * ∑' n : ℕ+,
          (σ 1 n : ℂ) * cexp (2 * π * Complex.I * (n : ℂ) * (z : ℂ)))
      ∧ ((Λ : ArithmeticFunction ℝ) * ↑(σ 1) =
          (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(ArithmeticFunction.pow 1)) :=
  ⟨E₂_eq_sigma_qexp, RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one⟩

/-- Layer 3 — the control leg-flip bound (re-export). -/
alias control_leg_flip_bound := MagicFunction.norm_modular_rewrite_Ioc_exp_bound

/-- Layer 4 — the archimedean endpoint (re-export). -/
alias convergence_archimedean_endpoint :=
  MagicFunction.integrable_norm_ψT'_z₁line_mul_one_div_pow_add_two

end RiemannHypothesis.PackingDictionary
