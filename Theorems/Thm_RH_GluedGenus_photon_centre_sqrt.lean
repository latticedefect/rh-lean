-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.photon_centre_sqrt
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_photon_centre_sqrt
import Definitions.Def_U64_Ladder
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace RH.GluedGenus

section
open Finset

/-- **The photon at the centre, with `s = √p`.** For a natural `p > 0`, `p^{n−1} · (tr[2n−1] + tr[1])` at `s = √p` is
`photonEigen n p`. -/
@[blueprint "thm:rh-gluedgenus-photon-centre-sqrt"]
theorem photon_centre_sqrt (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : 0 < p) :
    (p : ℝ) ^ (n - 1) * (ladder (2 * n - 1) (Real.sqrt p) + ladder 1 (Real.sqrt p)) = (photonEigen n p : ℝ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_photon_centre_sqrt.solution

end

end RH.GluedGenus
