-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Thesis.LevyEnergy.autocorr_eq_spectral_real
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean; laid out at the pin as module Plans.Nov02.LevyEnergy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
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

/-- **Wiener–Khinchin at a real shift**: `A_g(u) = (1/π)∫₀^∞ ĝ(τ)² cos(τu) dτ`. -/
@[blueprint "thm:thesis-levyenergy-autocorr-eq-spectral-real"]
theorem autocorr_eq_spectral_real {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    autocorr g u = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
      cosTransform g τ ^ 2 * Real.cos (τ * u) := by p2m_exact_reverting @P2MW.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real.solution

end

end RH.Thesis.LevyEnergy
