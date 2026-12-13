-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry) :: RH.GluedGenus.photon_top_eq_rotationPlanes
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean; laid out at the pin as module Plans.Dec12.MyersPerry = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_photon_top_eq_rotationPlanes
import Definitions.Def_U64_Ladder
import Definitions.Def_U64_MyersPerry
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic

namespace RH.GluedGenus

section
open Finset

/-- **The photon ladder's top step is the rotation-plane count.** For `n ≥ 1`, the top term of `[2n−1]` is
`p^{rotationPlanes (2n)} = p^{n−1}` (with `p = s²`). On the proof path it identifies the top exponent of the photon's
principal ladder with the number of rotation planes in `D = 2n`. -/
@[blueprint "thm:rh-gluedgenus-photon-top-eq-rotationplanes"]
theorem photon_top_eq_rotationPlanes (n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
    ladder (2 * n - 1) s =
      ∑ j ∈ range (2 * n - 2), s ^ ((2 * j : ℤ) - (2 * n - 2 : ℕ)) + (s ^ 2) ^ rotationPlanes (2 * n) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_photon_top_eq_rotationPlanes.solution

end

end RH.GluedGenus
