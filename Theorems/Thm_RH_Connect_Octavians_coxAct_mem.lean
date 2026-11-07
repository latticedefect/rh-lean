-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.coxAct_mem
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_coxAct_mem
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.Octavians

section
open Matrix

/-- The E₈ Coxeter action maps the set of 240 unit octavians into itself. -/
@[blueprint "thm:rh-connect-octavians-coxact-mem"]
theorem coxAct_mem : ∀ u ∈ Omega, coxAct u ∈ Omega := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_coxAct_mem.solution

end

end RH.Connect.Octavians
