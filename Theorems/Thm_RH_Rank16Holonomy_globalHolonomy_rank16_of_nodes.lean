-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Holonomy.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Holonomy) :: RH.Rank16Holonomy.globalHolonomy_rank16_of_nodes
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Holonomy.lean; laid out at the pin as module Plans.Dec13.Rank16Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_globalHolonomy_rank16_of_nodes
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Rank16Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- **The rank-16 global holonomy from the two nodes.** -/
@[blueprint "thm:rh-rank16holonomy-globalholonomy-rank16-of-nodes"]
theorem globalHolonomy_rank16_of_nodes (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) : GlobalHolonomy (rank16 nbrOdd) := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_globalHolonomy_rank16_of_nodes.solution

end

end RH.Rank16Holonomy
