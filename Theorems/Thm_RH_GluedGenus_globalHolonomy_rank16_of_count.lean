-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Rank16Count) :: RH.GluedGenus.globalHolonomy_rank16_of_count
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean; laid out at the pin as module Plans.Dec12.Rank16Count = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_globalHolonomy_rank16_of_count
import Definitions.Def_U64_Congruence691
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Rank16Count
import Definitions.Def_U64_Rank16Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic

namespace RH.GluedGenus

section
open RH.Rank16Holonomy

/-- **The rank-16 holonomy from the genus and `ρ_Δ`.** If the rank-16 gluing satisfies Ward and reciprocity at every
prime and has the `D16⁺`-neighbour count `CountCL` at every odd prime, and Deligne's `ρ_Δ` exists at one prime `ℓ`, then
`GlobalHolonomy (rank16 nbrOdd)`. On the proof path it is the rank-16 global holonomy with the genus's own neighbour data
and one cited representation, `ρ_Δ`. -/
@[blueprint "thm:rh-gluedgenus-globalholonomy-rank16-of-count"]
theorem globalHolonomy_rank16_of_count (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) : GlobalHolonomy (rank16 nbrOdd) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_globalHolonomy_rank16_of_count.solution

end

end RH.GluedGenus
