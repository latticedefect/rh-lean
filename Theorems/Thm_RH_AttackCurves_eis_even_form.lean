-- GENERATED statement from intake/raw/plans_2026-11-03/attack_curves/Rung.lean@28098772 (whole file; commit 28098772, E8 rung D=8m multiplier sign) :: RH.AttackCurves.eis_even_form
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rung.lean; laid out at the pin as module Plans.Nov03.Rung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_AttackCurves_eis_even_form
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.AttackCurves

section
open Complex

/-- For the Eisenstein multiplier, with m ≥ 1 and complex u with 2m - u not a nonpositive integer and 2m - u ≠ 1, (2π)^(-(2m+u)) Γ(2m+u) ζ(2m+u) ζ(1 - (2m-u)) = 2(-1)^m ((2π)^(4m))⁻¹ cos(πu/2) Γ(2m+u) Γ(2m-u) ζ(2m+u) ζ(2m-u). -/
@[blueprint "thm:rh-attackcurves-eis-even-form"]
theorem eis_even_form (m : ℕ) (hm : 1 ≤ m) (u : ℂ) (hs1 : ∀ n : ℕ, (2 * m - u : ℂ) ≠ -n)
    (hs2 : (2 * m - u : ℂ) ≠ 1) :
    (2 * (Real.pi : ℂ)) ^ (-((2 * m + u : ℂ))) * Gamma (2 * m + u) * riemannZeta (2 * m + u)
      * riemannZeta (1 - (2 * m - u))
    = 2 * (-1) ^ m * ((2 * (Real.pi : ℂ)) ^ (4 * m))⁻¹ * Complex.cos (Real.pi * u / 2)
        * Gamma (2 * m + u) * Gamma (2 * m - u) * riemannZeta (2 * m + u) * riemannZeta (2 * m - u) := by p2m_exact_reverting @P2MW.S_RH_AttackCurves_eis_even_form.solution

end

end RH.AttackCurves
