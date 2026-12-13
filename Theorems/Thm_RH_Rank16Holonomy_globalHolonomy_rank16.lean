-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.globalHolonomy_rank16
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_globalHolonomy_rank16
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Rank16Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- **The reduction.** -/
@[blueprint "thm:rh-rank16holonomy-globalholonomy-rank16"]
theorem globalHolonomy_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hχ : CyclotomicAt ℓ) (hD : DeligneDelta ℓ) :
    GlobalHolonomy (rank16 nbrOdd) := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_globalHolonomy_rank16.solution

end

end RH.Rank16Holonomy
