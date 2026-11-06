-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.eI_sq
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_eI_sq
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.Octavians

section
open Matrix

/-- Each imaginary octonion unit squares to -1. -/
@[blueprint "thm:rh-connect-octavians-ei-sq"]
theorem eI_sq : ∀ i : Fin 7, Oct.mul (eI i) (eI i) = (Oct.e 0).neg := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_eI_sq.solution

end

end RH.Connect.Octavians
