-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.fano_pairs
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_fano_pairs
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Fin.Basic

namespace RH.Connect.Octavians

section
open Matrix

/-- Any two distinct points of the Fano plane lie on exactly one line. -/
@[blueprint "thm:rh-connect-octavians-fano-pairs"]
theorem fano_pairs : ∀ i j : Fin 7, i ≠ j → (fanoLines.filter (fun l => i ∈ l ∧ j ∈ l)).length = 1 := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_fano_pairs.solution

end

end RH.Connect.Octavians
