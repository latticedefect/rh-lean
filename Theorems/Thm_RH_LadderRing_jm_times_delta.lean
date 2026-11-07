-- GENERATED statement from intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean@31bb9dd9 (whole file; commit 31bb9dd9, the E8 ladder ring: Delta from Theta_E8 and E6) :: RH.LadderRing.jm_times_delta
-- (intake copy intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean; laid out at the pin as module Plans.Nov03.LadderRing = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LadderRing_jm_times_delta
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

/-- For every n < 11, the Cauchy product of dq and jm at n equals leechc n. -/
@[blueprint "thm:rh-ladderring-jm-times-delta"]
theorem jm_times_delta : ∀ n ∈ Finset.range 11, cauchy dq jm n = leechc n := by p2m_exact_reverting @P2MW.S_RH_LadderRing_jm_times_delta.solution

end

end RH.LadderRing
