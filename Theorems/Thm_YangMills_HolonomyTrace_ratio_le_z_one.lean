-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.ratio_le_z_one
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_ratio_le_z_one
import Definitions.Def_U64_HolonomyTrace
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace

section
open Finset MeasureTheory
open TraceConcentration
variable {α : Type*} [Fintype α] (L : Letters α) {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **Anywhere below the Hagedorn point there is a gap.** If `0 < z 1 < 1`, a spectrum whose trace is dominated
at every large period has `λ_j/λ₁ ≤ z 1` off the top. -/
@[blueprint "thm:yangmills-holonomytrace-ratio-le-z-one"]
theorem ratio_le_z_one (hz0 : 0 < L.z 1) (hz1 : L.z 1 < 1) (n₀ : ℕ)
    (hdom : ∀ n, n₀ ≤ n → ∃ K, Dominated L S n K) (j : ι) (hj : j ≠ S.top) :
    S.lam j / S.lam S.top ≤ L.z 1 := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_ratio_le_z_one.solution

end

end YangMills.HolonomyTrace
