-- GENERATED statement from intake/raw/plans_2026-10-31/throat/ThroatGram.lean@9f5eb57 (namespace RH.Thesis.Throat) :: RH.Thesis.Throat.arch_split
-- (intake copy intake/raw/plans_2026-10-31/throat/ThroatGram.lean; laid out at the pin as module Plans.Oct31.ThroatGram = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Throat_arch_split
import Definitions.Def_RH_Thesis_Throat
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Throat

open RH.Thesis MeasureTheory

@[blueprint "thm:thesis-throat-arch-split"]
theorem arch_split (g : ℝ → ℝ)
    (hP : IntegrableOn (fun τ => cosTransform g τ ^ 2 * kPos τ) (Set.Ioi 0))
    (hN : IntegrableOn (fun τ => cosTransform g τ ^ 2 * kNeg τ) (Set.Ioi 0)) :
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kPos τ)
        - ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ := by p2m_exact_reverting @P2MW.S_RH_Thesis_Throat_arch_split.solution

end RH.Thesis.Throat
