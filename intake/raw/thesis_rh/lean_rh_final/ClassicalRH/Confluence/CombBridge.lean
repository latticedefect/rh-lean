import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import ClassicalRH.Confluence.SigmaTower
import ClassicalRH.Confluence.StabilityTheorem

/-!
# `CombBridge` — the comb's weights bound to the crystal's row sums

**The first formal thread between the tree's two towers.** Tower 1
(`StabilityTheorem.weilForm`) subtracts the prime comb
`Σ Λ(n)n^{−1/2}A_g(log n)`; Tower 2 carries the crystal's photon line —
row sums of every Brandt Hecke matrix equal σ₁(n)
(`PhotonLine.ward_row_sums` at 167; receipt 124 for all n ≤ 30) with
L-series ζ(s)ζ(s−1) (`SigmaTower.tower_line_brandt`). Until this module
the two towers shared NO Lean statement (grep-verified 2026-07-03).

The bridge is one Dirichlet-algebra identity: from Mathlib's
`vonMangoldt_mul_zeta` (Λ ∗ ζ = log) and `zeta_mul_pow_eq_sigma`
(ζ ∗ id = σ₁), multiplying the first by `id`:

  **Λ ∗ σ₁ = log ∗ id**

— the von Mangoldt weights of the comb are DETERMINED by the crystal's
row-sum function through exact arithmetic (the content receipt 135a
verified symbolically: Λ(2..5) recovered from Brandt row sums, zero
tolerance; this module is that recursion's closed form). Statements
fixed by the ledger; fillers may not alter them.
-/

namespace ClassicalRH.Confluence.CombBridge

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- The photon line's arithmetic function: `σ₁ = ζ ∗ id` (the k = 1
instance of Mathlib's `zeta_mul_pow_eq_sigma` — the same identity
`SigmaTower` uses; the crystal's row sums are its values, receipt 124). -/
theorem sigma_one_eq_zeta_mul_id :
    (ζ * pow 1 : ArithmeticFunction ℕ) = sigma 1 := by
  exact zeta_mul_pow_eq_sigma

/-- **THE COMB BRIDGE**: `Λ ∗ σ₁ = log ∗ id` — the prime comb's weights
(Tower 1, `weilForm`'s subtracted term) and the crystal's row-sum
function (Tower 2, the photon line) satisfy one exact Dirichlet
identity; with `σ₁(1) = 1` a unit, Λ is DETERMINED by σ₁. Receipt 135a
is this identity's numerical shadow (Λ(2..5) from Brandt row sums,
symbolically exact). -/
theorem vonMangoldt_mul_sigma_one :
    (Λ : ArithmeticFunction ℝ) * ↑(sigma 1) =
      (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(pow 1) := by
  rw [← sigma_one_eq_zeta_mul_id, natCoe_mul, ← mul_assoc, vonMangoldt_mul_zeta]

end ClassicalRH.Confluence.CombBridge
