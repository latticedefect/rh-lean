-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.goldBlock_trace
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtGolden_goldBlock_trace
import Definitions.Def_RH_Lattice_BrandtGolden
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- `goldBlock.trace = -1`. -/
@[blueprint "thm:rh-connect-brandtgolden-goldblock-trace"]
theorem goldBlock_trace : goldBlock.trace = -1 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtGolden_goldBlock_trace.solution

end

end RH.Connect.BrandtGolden
