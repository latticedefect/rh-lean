-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceConcentration) :: YangMills.TraceConcentration.sum_sq_le_sq_sum
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean; laid out at the pin as module Plans.Nov15.TraceConcentration = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceConcentration_sum_sq_le_sq_sum
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace YangMills.TraceConcentration

section
open Finset

@[blueprint "thm:yangmills-traceconcentration-sum-sq-le-sq-sum"]
lemma sum_sq_le_sq_sum {ι : Type*} (T : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ T, 0 ≤ b i) :
    ∑ i ∈ T, b i ^ 2 ≤ (∑ i ∈ T, b i) ^ 2 := by p2m_exact_reverting @P2MW.S_YangMills_TraceConcentration_sum_sq_le_sq_sum.solution

end

end YangMills.TraceConcentration
