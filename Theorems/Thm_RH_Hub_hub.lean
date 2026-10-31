-- GENERATED statement from intake/raw/plans_2026-10-31/hub/Hub.lean@dbc2b90 (namespace RH.Hub) :: RH.Hub.hub
-- (intake copy intake/raw/plans_2026-10-31/hub/Hub.lean; laid out at the pin as module Plans.Oct31.Hub = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hub_hub
import Definitions.Def_RH_Hub
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.List.TFAE
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Hub

/-- **The hub.** -/
@[blueprint "thm:rh-hub-hub"]
theorem hub : List.TFAE [Leaf, RiemannHypothesis, RH.Thesis.RiemannHypothesis, RH.Thesis.StabilityHypothesis,
    RH.Thesis.PhotonFree.PhotonFreePositivity, SelfAdjointFace] := by p2m_exact_reverting @P2MW.S_RH_Hub_hub.solution

end RH.Hub
