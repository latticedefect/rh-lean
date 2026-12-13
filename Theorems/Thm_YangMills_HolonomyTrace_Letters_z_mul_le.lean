-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.Letters.z_mul_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_Letters_z_mul_le
import Definitions.Def_U64_HolonomyTrace
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace.Letters

section
open Finset MeasureTheory
variable {α : Type*} [Fintype α] (L : Letters α)

/-- **A letter that winds `k` times costs at least `k` single windings**: `z (k n) ≤ (z n)^k`. -/
@[blueprint "thm:yangmills-holonomytrace-letters-z-mul-le"]
theorem z_mul_le (k n : ℕ) (hk : 1 ≤ k) : L.z (k * n) ≤ L.z n ^ k := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_Letters_z_mul_le.solution

end

end YangMills.HolonomyTrace.Letters
