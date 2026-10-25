/-
# LambertZetaWeld — E₂'s Lambert series is priced by ζ(−1)

Ledger 2026-07-11 (the CDC/octonion/Lambert integration, Tom's chain):
the orbit census's generating function is E₂'s Lambert series — the
corpus proves `E₂ = 1 − 24·Σ σ₁(n)qⁿ` THROUGH the Lambert form
Σ n·qⁿ/(1−qⁿ) = Σ σ₁(n)qⁿ (`SpherePacking/ModularForms/FG/
Positivity.lean`, `E₂_eq_sigma_qexp`, public, sorry-free) — and the
coefficient −24 IS 2/ζ(−1) (kernel:
`MassZetaWeld.twentyfour_eq_neg_two_div_zeta`). Composed: the anomaly
carrier E₂ (the modular incarnation of ζ's pole, the record's reading)
carries the class-number census with the paid mode's price ζ(−1) as
its coupling constant — the same constant as the crystal's Eichler
mass and the comb's single negative weight (H(0), `ClassNumberComb`).
Background lane: no root-socket claim.
-/
import ClassicalRH.Confluence.MassZetaWeld
import SpherePacking.ModularForms.FG.Positivity

namespace ClassicalRH.Confluence.LambertZetaWeld

open ArithmeticFunction Complex Real

/-- **THE LAMBERT WELD**: E₂'s σ₁ q-expansion (the orbit census's
generating function, proved in the corpus via the Lambert series) with
its coefficient written as the paid mode's price: −24 = 2/ζ(−1). -/
theorem E₂_lambert_priced_by_zeta (z : UpperHalfPlane) :
    E₂ z = 1 + (2 / riemannZeta (-1)) *
      ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
        cexp (2 * π * Complex.I * (n : ℂ) * (z : ℂ)) := by
  rw [E₂_eq_sigma_qexp z, MassZetaWeld.zeta_neg_one]
  norm_num
  ring

end ClassicalRH.Confluence.LambertZetaWeld
