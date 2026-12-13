-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.Letters.confined_le_exp
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_Letters_confined_le_exp
import Definitions.Def_U64_HolonomyTrace
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace.Letters

section
open Finset MeasureTheory
variable {α : Type*} [Fintype α] (L : Letters α)

/-- **The confined partition function is of order one below the Hagedorn point**:
`∏_{k=1}^{K} (1 − z (k n))⁻¹ ≤ exp(z n/(1 − z n)²)` for every `K`, when `z n < 1`. -/
@[blueprint "thm:yangmills-holonomytrace-letters-confined-le-exp"]
theorem confined_le_exp (K n : ℕ) (hz : L.z n < 1) : L.confined K n ≤ Real.exp (L.B n) := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_Letters_confined_le_exp.solution

end

end YangMills.HolonomyTrace.Letters
