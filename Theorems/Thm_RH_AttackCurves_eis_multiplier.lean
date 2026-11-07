-- GENERATED statement from intake/raw/plans_2026-11-03/attack_curves/Rung.lean@28098772 (whole file; commit 28098772, E8 rung D=8m multiplier sign) :: RH.AttackCurves.eis_multiplier
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rung.lean; laid out at the pin as module Plans.Nov03.Rung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_AttackCurves_eis_multiplier
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.AttackCurves

section
open Complex

/-- For the Eisenstein multiplier, with m ≥ 1 and real t, (2π)^(-(2m+it)) Γ(2m+it) ζ(2m+it) ζ(1 - (2m-it)) equals the real number (-1)^m · 2 · ((2π)^(4m))⁻¹ · cosh(πt/2) · ‖Γ(2m+it)‖² · ‖ζ(2m+it)‖². -/
@[blueprint "thm:rh-attackcurves-eis-multiplier"]
theorem eis_multiplier (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    (2 * (Real.pi : ℂ)) ^ (-((2 * m + t * I : ℂ))) * Gamma (2 * m + t * I) * riemannZeta (2 * m + t * I)
      * riemannZeta (1 - (2 * m - t * I))
    = (((-1 : ℝ) ^ m * 2 * ((2 * Real.pi) ^ (4 * m))⁻¹ * Real.cosh (Real.pi * t / 2)
        * ‖Gamma (2 * m + t * I)‖ ^ 2 * ‖riemannZeta (2 * m + t * I)‖ ^ 2 : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_AttackCurves_eis_multiplier.solution

end

end RH.AttackCurves
