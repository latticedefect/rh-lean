-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.Omega_quaternion_lines
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_Omega_quaternion_lines
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.Octavians

section
open Matrix

/-- `fanoLines.map (fun l => (Omega.filter (OnLine l)).length) = [8, 8, 24, 8, 24, 24, 8]`. -/
@[blueprint "thm:rh-connect-octavians-omega-quaternion-lines"]
theorem Omega_quaternion_lines : fanoLines.map (fun l => (Omega.filter (OnLine l)).length) = [8, 8, 24, 8, 24, 24, 8] := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_Omega_quaternion_lines.solution

end

end RH.Connect.Octavians
