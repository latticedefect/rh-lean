-- GENERATED statement from intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean@31bb9dd9 (whole file; commit 31bb9dd9, the E8 ladder ring: Delta from Theta_E8 and E6) :: RH.LadderRing.coefficient_196884
-- (intake copy intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean; laid out at the pin as module Plans.Nov03.LadderRing = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LadderRing_coefficient_196884
import Definitions.Def_RH_Triangle_LadderRing
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- jm 0 = 1, jm 1 = 24, jm 2 = 196884, jm 2 = p24 2 · leechc 0 + p24 1 · leechc 1 + p24 0 · leechc 2, p24 2 = 324, leechc 0 = 1, leechc 1 = 0, leechc 2 = 196560, 196884 = 196560 + 324 and 196884 = 196883 + 1. -/
@[blueprint "thm:rh-ladderring-coefficient-196884"]
theorem coefficient_196884 :
    jm 0 = 1 ∧ jm 1 = 24 ∧ jm 2 = 196884 ∧
    jm 2 = p24 2 * leechc 0 + p24 1 * leechc 1 + p24 0 * leechc 2 ∧
    p24 2 = 324 ∧ leechc 0 = 1 ∧ leechc 1 = 0 ∧ leechc 2 = 196560 ∧
    (196884 : ℤ) = 196560 + 324 ∧ (196884 : ℤ) = 196883 + 1 := by p2m_exact_reverting @P2MW.S_RH_LadderRing_coefficient_196884.solution

end

end RH.LadderRing
