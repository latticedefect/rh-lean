-- GENERATED statement from intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean@be609d42 (lines 1-2, 31-590; commit be609d42, Seth Schultz's Landau lemma on nonnegative Mellin transforms, his file as it is apart from its header comment) :: DesertTargetAudit.V305.taylor_step
-- (intake copy intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean; laid out at the pin as module Plans.Nov15.NonnegativeMellinBoundary = config preamble + lines 1-2, 31-590 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_DesertTargetAudit_V305_taylor_step
import Definitions.Def_NonnegativeMellinBoundary
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

@[blueprint "thm:deserttargetaudit-v305-taylor-step"]
theorem taylor_step (h : ℝ → ℝ) (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x) {c ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∀ s : ℂ, c < s.re → IntegrableOn (tailFun h s) (Ioi 1))
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (c : ℂ) ρ))
    (hGT : ∀ z ∈ Metric.ball (c : ℂ) ρ, c < z.re → G z = tailMellin h z) :
    IntegrableOn (tailFun h ((c - ρ / 8 : ℝ) : ℂ)) (Ioi 1) := by p2m_exact_reverting @P2MW.S_DesertTargetAudit_V305_taylor_step.solution

end

end DesertTargetAudit.V305
