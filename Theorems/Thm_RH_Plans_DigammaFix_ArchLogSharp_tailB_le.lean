-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.ArchLogSharp.tailB_le
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean; laid out at the pin as module Plans.Nov02.ArchLogSharp = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_ArchLogSharp_tailB_le
import Definitions.Def_RH_Plans_DigammaFix_ArchLogSharp
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Plans.DigammaFix.ArchLogSharp

section
open Filter Topology

/-- **The rate.** For `y >= 1`, `tailB y <= 4/(y - 3/4)`. -/
@[blueprint "thm:rh-plans-digammafix-archlogsharp-tailb-le"]
theorem tailB_le {y : ℝ} (hy : 1 ≤ y) : tailB y ≤ 4 / (y - 3 / 4) := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_ArchLogSharp_tailB_le.solution

end

end RH.Plans.DigammaFix.ArchLogSharp
