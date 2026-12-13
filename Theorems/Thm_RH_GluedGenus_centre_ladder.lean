-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.centre_ladder
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_centre_ladder
import Definitions.Def_U64_Ladder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic

namespace RH.GluedGenus

section
open Finset

/-- **Centring a ladder.** `s^{d−1} · tr[d] = 1 + s² + ⋯ + s^{2(d−1)}`: multiplying the `d`-step ladder by the top of its
own spin clears the half-integer exponents. On the proof path it is the step from a ladder to an integer eigenvalue. -/
@[blueprint "thm:rh-gluedgenus-centre-ladder"]
theorem centre_ladder (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : s ≠ 0) :
    s ^ (d - 1) * ladder d s = ∑ j ∈ range d, (s ^ 2) ^ j := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_centre_ladder.solution

end

end RH.GluedGenus
