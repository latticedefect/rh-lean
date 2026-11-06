-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt characteristic polynomial factors) :: RH.Connect.BrandtCharpoly.trace_B
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean; laid out at the pin as module Plans.Nov01.BrandtCharpoly = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtCharpoly_trace_B
import Definitions.Def_RH_Tower_BrandtCharpoly
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.Connect.BrandtCharpoly

section
open Matrix

/-- The trace of the 15 by 15 integer matrix brandt167 is 4. -/
@[blueprint "thm:rh-connect-brandtcharpoly-trace-b"]
theorem trace_B : brandt167.trace = 4 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtCharpoly_trace_B.solution

end

end RH.Connect.BrandtCharpoly
