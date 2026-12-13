-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Defs.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Defs) :: RH.Rank16Holonomy.N16_sub_mu16
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Defs.lean; laid out at the pin as module Plans.Dec13.Rank16Defs = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_N16_sub_mu16
import Definitions.Def_U64_Rank16Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Rat.Defs

namespace RH.Rank16Holonomy

section

/-- The two traces differ by `(1 + p + p² + p³)(1 + p¹¹ − τ(p))`, Chenevier–Lannes' difference (Ramanujan's `691`). -/
@[blueprint "thm:rh-rank16holonomy-n16-sub-mu16"]
theorem N16_sub_mu16 (p : ℕ) :
    N16 p - mu16 p = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p) := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_N16_sub_mu16.solution

end

end RH.Rank16Holonomy
