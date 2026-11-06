-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.Omega_integral
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_Omega_integral
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.Octavians

section
open Matrix

/-- For all `u, v ∈ Omega`, `Oct.dot u v % 2 = 0`. -/
@[blueprint "thm:rh-connect-octavians-omega-integral"]
theorem Omega_integral : ∀ u ∈ Omega, ∀ v ∈ Omega, Oct.dot u v % 2 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_Omega_integral.solution

end

end RH.Connect.Octavians
