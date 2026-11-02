-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Thesis.LevyEnergy.termK_eq_integral
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean; laid out at the pin as module Plans.Nov02.LevyEnergy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_LevyEnergy_termK_eq_integral
import Definitions.Def_RH_Thesis_CC
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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
open MeasureTheory Filter Topology RH.Thesis RH.Thesis.CC
open scoped FourierTransform ArithmeticFunction

/-- **The Lorentzian tail as a Laplace transform**:
`termK n τ = ∫₀^∞ 2e^{−(2n+½)u}(1 − cos τu) du`. -/
@[blueprint "thm:thesis-levyenergy-termk-eq-integral"]
theorem termK_eq_integral (n : ℕ) (τ : ℝ) :
    termK n τ = ∫ u in Set.Ioi (0 : ℝ),
      2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (1 - Real.cos (τ * u)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_LevyEnergy_termK_eq_integral.solution

end

end RH.Thesis.LevyEnergy
