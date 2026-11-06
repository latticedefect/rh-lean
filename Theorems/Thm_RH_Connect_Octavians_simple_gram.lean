-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.simple_gram
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_simple_gram
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.Octavians

section
open Matrix

/-- `Oct.dot (simpleRoots i) (simpleRoots j) = 2 * cartanE8 i j` for all `i j`. -/
@[blueprint "thm:rh-connect-octavians-simple-gram"]
theorem simple_gram : ∀ i j, Oct.dot (simpleRoots i) (simpleRoots j) = 2 * cartanE8 i j := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_simple_gram.solution

end

end RH.Connect.Octavians
