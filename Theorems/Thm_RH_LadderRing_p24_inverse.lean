-- GENERATED statement from intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean@31bb9dd9 (whole file; commit 31bb9dd9, the E8 ladder ring: Delta from Theta_E8 and E6) :: RH.LadderRing.p24_inverse
-- (intake copy intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean; laid out at the pin as module Plans.Nov03.LadderRing = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LadderRing_p24_inverse
import Definitions.Def_RH_Triangle_LadderRing
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- For every n < 11, the Cauchy product of dq and p24 at n is 1 if n = 0 and 0 otherwise. -/
@[blueprint "thm:rh-ladderring-p24-inverse"]
theorem p24_inverse : ∀ n ∈ Finset.range 11, cauchy dq p24 n = if n = 0 then 1 else 0 := by p2m_exact_reverting @P2MW.S_RH_LadderRing_p24_inverse.solution

end

end RH.LadderRing
