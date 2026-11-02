-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Thesis.LevyEnergy.sq_sub_autocorr_nonneg
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean; laid out at the pin as module Plans.Nov02.LevyEnergy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_LevyEnergy_sq_sub_autocorr_nonneg
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.LevyEnergy

section
open MeasureTheory Filter Topology RH.Thesis
open scoped FourierTransform ArithmeticFunction

/-- `‖g‖² − A_g(u) = ½‖g(·+u) − g‖² ≥ 0`. -/
@[blueprint "thm:thesis-levyenergy-sq-sub-autocorr-nonneg"]
theorem sq_sub_autocorr_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    0 ≤ (∫ w, g w ^ 2) - autocorr g u := by p2m_exact_reverting @P2MW.S_RH_Thesis_LevyEnergy_sq_sub_autocorr_nonneg.solution

end

end RH.Thesis.LevyEnergy
