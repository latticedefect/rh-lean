-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.Letters.geom_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_Letters_geom_le
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace.Letters

section
open Finset MeasureTheory
variable {α : Type*} [Fintype α] (L : Letters α)

/-- A geometric partial sum: `Σ_{k<K} z^{k+1} ≤ z/(1 − z)` for `0 ≤ z < 1`. -/
@[blueprint "thm:yangmills-holonomytrace-letters-geom-le"]
lemma geom_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (K : ℕ) : ∑ k ∈ range K, z ^ (k + 1) ≤ z / (1 - z) := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_Letters_geom_le.solution

end

end YangMills.HolonomyTrace.Letters
