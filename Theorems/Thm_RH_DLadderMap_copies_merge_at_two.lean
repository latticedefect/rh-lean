-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DLadderMap.lean@a3f53b2a (whole file; commit a3f53b2a, the D-ladder relabelling identities) :: RH.Plans.Hammer.DLadderMap.copies_merge_at_two
-- (intake copy intake/raw/plans_2026-11-05/hammer/DLadderMap.lean; laid out at the pin as module Plans.Nov05.DLadderMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadderMap_copies_merge_at_two
import Definitions.Def_RH_LineCount_DLadderMap
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.DLadderMap

section

/-- At D = 2 the second copy of rho equals the first. -/
@[blueprint "thm:rh-dladdermap-copies-merge-at-two"]
theorem copies_merge_at_two (ρ : ℂ) : copy2 2 ρ = copy1 ρ := by p2m_exact_reverting @P2MW.S_RH_DLadderMap_copies_merge_at_two.solution

end

end RH.DLadderMap
