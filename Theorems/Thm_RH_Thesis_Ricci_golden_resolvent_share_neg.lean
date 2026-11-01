-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/RemainderSplit.lean@591b577 (namespace RH.Thesis.Ricci) :: RH.Thesis.Ricci.golden_resolvent_share_neg
-- (intake copy intake/raw/plans_2026-10-31/ricci/RemainderSplit.lean; laid out at the pin as module Plans.Oct31.RemainderSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_golden_resolvent_share_neg
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Ricci

section
open Real

/-- For `β > 2` (in particular `β = α⁻¹`) the golden share is negative. -/
@[blueprint "thm:thesis-ricci-golden-resolvent-share-neg"]
theorem golden_resolvent_share_neg {β : ℝ} (hβ : 2 < β) : (2 - β) / (β ^ 2 + β - 1) < 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_golden_resolvent_share_neg.solution

end

end RH.Thesis.Ricci
