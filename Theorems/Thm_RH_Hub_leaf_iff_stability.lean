-- GENERATED statement from intake/raw/plans_2026-10-31/hub/Hub.lean@dbc2b90 (namespace RH.Hub) :: RH.Hub.leaf_iff_stability
-- (intake copy intake/raw/plans_2026-10-31/hub/Hub.lean; laid out at the pin as module Plans.Oct31.Hub = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hub_leaf_iff_stability
import Definitions.Def_RH_Hub
import Definitions.Def_RH_Thesis_WeilForm

namespace RH.Hub

@[blueprint "thm:rh-hub-leaf-iff-stability"]
theorem leaf_iff_stability : Leaf ↔ RH.Thesis.StabilityHypothesis := by p2m_exact_reverting @P2MW.S_RH_Hub_leaf_iff_stability.solution

end RH.Hub
