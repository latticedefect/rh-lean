-- GENERATED statement from intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean@be609d42 (lines 1-2, 31-590; commit be609d42, Seth Schultz's Landau lemma on nonnegative Mellin transforms, his file as it is apart from its header comment) :: DesertTargetAudit.V305.nonnegative_mellin_integrable_of_entire_relation
-- (intake copy intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean; laid out at the pin as module Plans.Nov15.NonnegativeMellinBoundary = config preamble + lines 1-2, 31-590 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_DesertTargetAudit_V305_nonnegative_mellin_integrable_of_entire_relation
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
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

@[blueprint "thm:deserttargetaudit-v305-nonnegative-mellin-integrable-of-entire-relation"]
theorem nonnegative_mellin_integrable_of_entire_relation
    (h : ℝ → ℝ) (P Q : ℂ → ℂ) (b r0 : ℝ)
    (hloc : MeasureTheory.LocallyIntegrableOn h (Set.Ioi 1))
    (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x)
    (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (hnz : ∀ r : ℝ, b < r → P (r : ℂ) ≠ 0)
    (hinit : MeasureTheory.IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-(r0 : ℂ) - (1 / 2 : ℂ)) * (h x : ℂ))
      (Set.Ioi 1))
    (hrel : ∀ s : ℂ, max b r0 < s.re →
      P s * tailMellin h s = Q s) :
    ∀ s : ℂ, b < s.re → MeasureTheory.IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ))
      (Set.Ioi 1) := by p2m_exact_reverting @P2MW.S_DesertTargetAudit_V305_nonnegative_mellin_integrable_of_entire_relation.solution

end

end DesertTargetAudit.V305
