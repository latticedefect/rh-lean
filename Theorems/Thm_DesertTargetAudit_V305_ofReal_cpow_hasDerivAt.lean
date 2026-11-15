-- GENERATED statement from intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean@be609d42 (lines 1-2, 31-590; commit be609d42, Seth Schultz's Landau lemma on nonnegative Mellin transforms, his file as it is apart from its header comment) :: DesertTargetAudit.V305.ofReal_cpow_hasDerivAt
-- (intake copy intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean; laid out at the pin as module Plans.Nov15.NonnegativeMellinBoundary = config preamble + lines 1-2, 31-590 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_DesertTargetAudit_V305_ofReal_cpow_hasDerivAt
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

/-- Copied pattern from the compiled V298 `cpow_hasDerivAt`. -/
@[blueprint "thm:deserttargetaudit-v305-ofreal-cpow-hasderivat"]
theorem ofReal_cpow_hasDerivAt (z : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) ((u : ℂ) ^ z * (((u⁻¹ : ℝ) : ℂ) * z)) u := by p2m_exact_reverting @P2MW.S_DesertTargetAudit_V305_ofReal_cpow_hasDerivAt.solution

end

end DesertTargetAudit.V305
