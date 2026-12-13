-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.photon_centre
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_photon_centre
import Definitions.Def_U64_Ladder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic

namespace RH.GluedGenus

section
open Finset

/-- **The photon at the centre `n − 1`.** For `n ≥ 1` and `p = s²`, `s ≠ 0`: `p^{n−1} · (tr[2n−1] + tr[1])` is
`1 + p + ⋯ + p^{2n−2} + p^{n−1}`. On the proof path it reads the constant eigenvalue of a rank-`2n` genus as the parameter
`[2n−1] ⊕ [1]` centred at `n − 1`. -/
@[blueprint "thm:rh-gluedgenus-photon-centre"]
theorem photon_centre (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    (s ^ 2) ^ (n - 1) * (ladder (2 * n - 1) s + ladder 1 s) =
      ∑ j ∈ range (2 * n - 1), (s ^ 2) ^ j + (s ^ 2) ^ (n - 1) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_photon_centre.solution

end

end RH.GluedGenus
