-- GENERATED statement from intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean@be609d42 (lines 1-2, 31-590; commit be609d42, Seth Schultz's Landau lemma on nonnegative Mellin transforms, his file as it is apart from its header comment) :: DesertTargetAudit.V305.logPow_zero
-- (intake copy intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean; laid out at the pin as module Plans.Nov15.NonnegativeMellinBoundary = config preamble + lines 1-2, 31-590 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_DesertTargetAudit_V305_logPow_zero
import Definitions.Def_NonnegativeMellinBoundary
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

@[blueprint "thm:deserttargetaudit-v305-logpow-zero"]
theorem logPow_zero (h : ℝ → ℝ) : logPow h 0 = h := by p2m_exact_reverting @P2MW.S_DesertTargetAudit_V305_logPow_zero.solution

end

end DesertTargetAudit.V305
