import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# `CombBridge` — the comb's weights bound to the crystal's row sums

The prime comb's von Mangoldt weights (`weilForm`'s subtracted term) and the
crystal's row-sum function σ₁ (the photon line, receipt 124) satisfy one exact
Dirichlet identity: **Λ ∗ σ₁ = log ∗ id**. With σ₁(1) = 1 a unit, Λ is
determined by σ₁ — the comb's arithmetic IS crystal data (receipt 135a's
closed form). Ported from 428's `Confluence/CombBridge.lean` (kernel-checked
there, 2026-07-03); proofs stand on Mathlib's `vonMangoldt_mul_zeta` and
`zeta_mul_pow_eq_sigma` alone.
-/

namespace RiemannHypothesis.CombBridge

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- The photon line's arithmetic function: `σ₁ = ζ ∗ id`. -/
theorem sigma_one_eq_zeta_mul_id :
    (ζ * pow 1 : ArithmeticFunction ℕ) = sigma 1 := by
  exact zeta_mul_pow_eq_sigma

/-- **THE COMB BRIDGE**: `Λ ∗ σ₁ = log ∗ id` — the prime comb's weights and
the crystal's row-sum function satisfy one exact Dirichlet identity. -/
theorem vonMangoldt_mul_sigma_one :
    (Λ : ArithmeticFunction ℝ) * ↑(sigma 1) =
      (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(pow 1) := by
  rw [← sigma_one_eq_zeta_mul_id, natCoe_mul, ← mul_assoc, vonMangoldt_mul_zeta]

end RiemannHypothesis.CombBridge
