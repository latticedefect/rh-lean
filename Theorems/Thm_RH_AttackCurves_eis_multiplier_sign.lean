-- GENERATED statement from intake/raw/plans_2026-11-03/attack_curves/Rung.lean@28098772 (whole file; commit 28098772, E8 rung D=8m multiplier sign) :: RH.AttackCurves.eis_multiplier_sign
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rung.lean; laid out at the pin as module Plans.Nov03.Rung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_AttackCurves_eis_multiplier_sign
import Definitions.Def_RH_Triangle_Rung
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.AttackCurves

section
open Complex

/-- For m ≥ 1 and real t, (-1)^m times the Eisenstein multiplier value eisMult m t is positive. -/
@[blueprint "thm:rh-attackcurves-eis-multiplier-sign"]
theorem eis_multiplier_sign (m : ℕ) (hm : 1 ≤ m) (t : ℝ) : 0 < (-1 : ℝ) ^ m * eisMult m t := by p2m_exact_reverting @P2MW.S_RH_AttackCurves_eis_multiplier_sign.solution

end

end RH.AttackCurves
