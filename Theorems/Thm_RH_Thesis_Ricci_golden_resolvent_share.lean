-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/RemainderSplit.lean@591b577 (namespace RH.Thesis.Ricci) :: RH.Thesis.Ricci.golden_resolvent_share
-- (intake copy intake/raw/plans_2026-10-31/ricci/RemainderSplit.lean; laid out at the pin as module Plans.Oct31.RemainderSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_golden_resolvent_share
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.Thesis.Ricci

section
open Real

/-- **The golden (W = −1) share of `Tr[B(βI - B)⁻¹]`.** -/
@[blueprint "thm:thesis-ricci-golden-resolvent-share"]
theorem golden_resolvent_share (β : ℝ) (h : β ^ 2 + β - 1 ≠ 0) :
    (-goldenRatio) / (β - -goldenRatio) + (-goldenConj) / (β - -goldenConj) = (2 - β) / (β ^ 2 + β - 1) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_golden_resolvent_share.solution

end

end RH.Thesis.Ricci
