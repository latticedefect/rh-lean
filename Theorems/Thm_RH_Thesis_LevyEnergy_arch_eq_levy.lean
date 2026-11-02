-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Thesis.LevyEnergy.arch_eq_levy
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean; laid out at the pin as module Plans.Nov02.LevyEnergy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_LevyEnergy_arch_eq_levy
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.LevyEnergy

section
open MeasureTheory Filter Topology RH.Thesis
open scoped FourierTransform ArithmeticFunction

/-- **(★) The archimedean term is `k(0)‖g‖²` plus the Lévy jump energy.** -/
@[blueprint "thm:thesis-levyenergy-arch-eq-levy"]
theorem arch_eq_levy {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ w, g w ^ 2) + levyEnergy g := by p2m_exact_reverting @P2MW.S_RH_Thesis_LevyEnergy_arch_eq_levy.solution

end

end RH.Thesis.LevyEnergy
