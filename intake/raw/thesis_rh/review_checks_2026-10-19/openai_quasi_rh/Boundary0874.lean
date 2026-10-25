import OAI.NumberTheory.DirichletL.Endpoint

/-!
# The endpoint certificate at boundary 0.874 (scratch test, 2026-10-20)

OpenAI's `balancedExponent` is the high-side exponent with their geometry baked in:
`C₀ = -1/48`, δ-coefficient `2/3`, slot length `ℓ = 1/6`, row exponent `h = 13/16`.
In general geometry these are `C₀ = -1 + l_x/2 - b/12 + h`, `(3 - 4 l_x - 2b)/2`, `ℓ`, `h`, with
`σ₀ = 11/12 - ℓ/4`. Boundary `437/500` with OpenAI's `b = 1/8` needs `ℓ = 64/375`,
`l_x = 2113/6000`, `h = 1637/2000`, i.e. `C₀ = -19/1200`, δ-coefficient `503/750`.
The row-count part (`balancedRowCount`) is OpenAI's own and is unchanged.
-/

namespace OAI.SevenEighths.Endpoint

/-- The high-side exponent with the four geometry constants exposed. -/
noncomputable def exponentAt (C0 cd cq h δ y : ℝ) : ℝ :=
  C0 + cd * δ + cq * δ * (1 / 2 - y) - h * (1 - balancedRowCount δ y)

/-- At OpenAI's constants this is exactly their `balancedExponent`. -/
theorem exponentAt_openai (δ y : ℝ) :
    exponentAt (-1 / 48) (2 / 3) (1 / 6) (13 / 16) δ y = balancedExponent δ y := by
  unfold exponentAt balancedExponent
  ring

/-- At the geometry required for boundary `437/500` (OpenAI's `b = 1/8`), the exponent is
positive at `δ = 97/250`, `y = 0`: the endpoint certificate (which needs it negative) fails. -/
theorem certificate_fails_at_0874 :
    0 < exponentAt (-19 / 1200) (503 / 750) (64 / 375) (1637 / 2000) (97 / 250) 0 := by
  unfold exponentAt balancedRowCount balancedCutoff balanceDenominator denominator primeWeight
  norm_num

end OAI.SevenEighths.Endpoint

#print axioms OAI.SevenEighths.Endpoint.exponentAt_openai
#print axioms OAI.SevenEighths.Endpoint.certificate_fails_at_0874
