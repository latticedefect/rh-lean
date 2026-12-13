-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Cyclotomic16) :: RH.Rank16Holonomy.cyclotomicAt
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean; laid out at the pin as module Plans.Dec13.Cyclotomic16 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_cyclotomicAt
import Definitions.Def_U64_Rank16Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic

namespace RH.Rank16Holonomy

section

/-- **The cyclotomic character.** -/
@[blueprint "thm:rh-rank16holonomy-cyclotomicat"]
theorem cyclotomicAt (ℓ : ℕ) [Fact ℓ.Prime] : CyclotomicAt ℓ := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_cyclotomicAt.solution

end

end RH.Rank16Holonomy
