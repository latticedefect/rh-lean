-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry) :: RH.GluedGenus.rotationPlanes_two_mul
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean; laid out at the pin as module Plans.Dec12.MyersPerry = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_rotationPlanes_two_mul
import Definitions.Def_U64_MyersPerry
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- In even dimension `D = 2n`, `n ≥ 1`, there are `n − 1` rotation planes. -/
@[blueprint "thm:rh-gluedgenus-rotationplanes-two-mul"]
theorem rotationPlanes_two_mul (n : ℕ) (hn : 1 ≤ n) : rotationPlanes (2 * n) = n - 1 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_rotationPlanes_two_mul.solution

end

end RH.GluedGenus
