-- NEW definition (no source): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §11. Def bundle Def_RH_Shot_TestH: testH.
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Complex.Basic

namespace RH.Shot

/-- The test function of a polynomial `p`: `H(s) = p(s) · p♯(1 − s)` (`p♯` = `p` with conjugated coefficients), so
`H(ρ) = p(ρ) · conj(p(1 − conj ρ))`. -/
noncomputable def testH (p : Polynomial ℂ) (s : ℂ) : ℂ :=
  p.eval s * (p.map (starRingEnd ℂ)).eval (1 - s)

end RH.Shot
