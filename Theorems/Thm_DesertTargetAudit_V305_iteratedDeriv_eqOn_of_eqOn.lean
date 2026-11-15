-- GENERATED statement from intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean@be609d42 (lines 1-2, 31-590; commit be609d42, Seth Schultz's Landau lemma on nonnegative Mellin transforms, his file as it is apart from its header comment) :: DesertTargetAudit.V305.iteratedDeriv_eqOn_of_eqOn
-- (intake copy intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean; laid out at the pin as module Plans.Nov15.NonnegativeMellinBoundary = config preamble + lines 1-2, 31-590 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_DesertTargetAudit_V305_iteratedDeriv_eqOn_of_eqOn
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

@[blueprint "thm:deserttargetaudit-v305-iteratedderiv-eqon-of-eqon"]
theorem iteratedDeriv_eqOn_of_eqOn {f g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hfg : Set.EqOn f g V) :
    ∀ n : ℕ, Set.EqOn (iteratedDeriv n f) (iteratedDeriv n g) V := by p2m_exact_reverting @P2MW.S_DesertTargetAudit_V305_iteratedDeriv_eqOn_of_eqOn.solution

end

end DesertTargetAudit.V305
