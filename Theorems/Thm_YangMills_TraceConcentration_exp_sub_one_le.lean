-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceConcentration) :: YangMills.TraceConcentration.exp_sub_one_le
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean; laid out at the pin as module Plans.Nov15.TraceConcentration = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceConcentration_exp_sub_one_le
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.TraceConcentration

section
open Finset

/-- `exp x − 1 ≤ x · exp x` for every real `x`. -/
@[blueprint "thm:yangmills-traceconcentration-exp-sub-one-le"]
lemma exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by p2m_exact_reverting @P2MW.S_YangMills_TraceConcentration_exp_sub_one_le.solution

end

end YangMills.TraceConcentration
