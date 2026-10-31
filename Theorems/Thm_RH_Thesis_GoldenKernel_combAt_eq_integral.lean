-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean@aed017b (namespace RH.Thesis.GoldenKernel) :: RH.Thesis.GoldenKernel.combAt_eq_integral
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean; laid out at the pin as module Plans.Oct31.GoldenKernel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenKernel_combAt_eq_integral
import Definitions.Def_RH_Thesis_GoldenKernel
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.GoldenKernel

open RH.Thesis MeasureTheory

@[blueprint "thm:thesis-goldenkernel-combat-eq-integral"]
theorem combAt_eq_integral (g : ℝ → ℝ) (lam y : ℝ)
    (hinv : ∀ t, autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t))
    (hint : ∀ t, IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * t)) (Set.Ioi 0)) :
    combAt lam y g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * primeCos lam y τ := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenKernel_combAt_eq_integral.solution

end RH.Thesis.GoldenKernel
