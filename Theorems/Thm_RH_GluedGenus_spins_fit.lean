-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.spins_fit
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_spins_fit
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- **The two spins fit.** `Δ`'s own spin `(12 − 1)/2` plus the top step `(4 − 1)/2` of its 4-ladder is the centre
`8 − 1` of rank 16: `11/2 + 3/2 = 7`. On the proof path it is why the matter's `Δ` (weight 12, Frobenius radius
`p^{11/2}`, Deligne) sits at the genus's centre `n − 1 = 7` once its 4-ladder is climbed. -/
@[blueprint "thm:rh-gluedgenus-spins-fit"]
theorem spins_fit : ((12 : ℚ) - 1) / 2 + ((4 : ℚ) - 1) / 2 = 8 - 1 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_spins_fit.solution

end

end RH.GluedGenus
