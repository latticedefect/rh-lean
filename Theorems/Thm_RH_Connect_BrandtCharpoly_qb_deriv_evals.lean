-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt characteristic polynomial factors) :: RH.Connect.BrandtCharpoly.qb_deriv_evals
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean; laid out at the pin as module Plans.Nov01.BrandtCharpoly = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtCharpoly_qb_deriv_evals
import Definitions.Def_RH_Tower_BrandtCharpoly
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.BrandtCharpoly

section
open Matrix

/-- The derivative of the polynomial with coefficients qbCoeffs, built by derivCoeffs, evaluates to 120 at 0 and 54 at 1. -/
@[blueprint "thm:rh-connect-brandtcharpoly-qb-deriv-evals"]
theorem qb_deriv_evals : evalInt (derivCoeffs qbCoeffs) 0 = 120 ∧ evalInt (derivCoeffs qbCoeffs) 1 = 54 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtCharpoly_qb_deriv_evals.solution

end

end RH.Connect.BrandtCharpoly
