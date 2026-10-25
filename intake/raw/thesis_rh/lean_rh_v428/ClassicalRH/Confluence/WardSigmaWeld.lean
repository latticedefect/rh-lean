import ClassicalRH.BrandtData
import ClassicalRH.Confluence.CombBridge

/-! # `WardSigmaWeld` — the crystal's literal rows ARE the sigma function's value
The chain crystal → σ₁ → Λ → weilForm's comb, closed at its first link: the
Brandt literal's row sums equal `ArithmeticFunction.sigma 1` evaluated at 2 —
the same arithmetic function CombBridge binds to Λ. Statements fixed by the
ledger; fillers may not alter them. -/

namespace ClassicalRH.Confluence.WardSigmaWeld

open ArithmeticFunction

/-- σ₁(2) = 3 — the divisor sum the photon carries. -/
theorem sigma_one_two : ArithmeticFunction.sigma 1 2 = 3 := by decide

/-- **The weld**: every row of the crystal's Brandt literal sums to
`σ₁(2)` — the crystal realizes the sigma function CombBridge feeds to Λ. -/
theorem ward_rows_realize_sigma :
    ∀ i : Fin 15, ∑ j : Fin 15, ClassicalRH.BrandtData.B167 i j =
      (ArithmeticFunction.sigma 1 2 : ℤ) := by decide

end ClassicalRH.Confluence.WardSigmaWeld
