-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt characteristic polynomial factors) :: RH.Connect.BrandtCharpoly.qb_evals
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean; laid out at the pin as module Plans.Nov01.BrandtCharpoly = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtCharpoly_qb_evals
import Definitions.Def_RH_Tower_BrandtCharpoly
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.BrandtCharpoly

section
open Matrix

/-- With qbCoeffs listed highest degree first, evalInt qbCoeffs gives 1, 9, -47, 13 at -1, 0, 1, 2 respectively. -/
@[blueprint "thm:rh-connect-brandtcharpoly-qb-evals"]
theorem qb_evals : evalInt qbCoeffs (-1) = 1 ∧ evalInt qbCoeffs 0 = 9 ∧ evalInt qbCoeffs 1 = -47 ∧ evalInt qbCoeffs 2 = 13 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtCharpoly_qb_evals.solution

end

end RH.Connect.BrandtCharpoly
