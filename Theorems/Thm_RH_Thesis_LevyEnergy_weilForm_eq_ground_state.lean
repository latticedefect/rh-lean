-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Thesis.LevyEnergy.weilForm_eq_ground_state
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean; laid out at the pin as module Plans.Nov02.LevyEnergy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_LevyEnergy_weilForm_eq_ground_state
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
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
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.LevyEnergy

section
open MeasureTheory Filter Topology RH.Thesis
open scoped FourierTransform ArithmeticFunction

/-- **The ground-state form of the Weil form**:
`W_x(g) = 2M₀² + E(g) + C_x(g) + (k(0) − 2S_x)‖g‖²`. Stability at level `x` is the
bound `2M₀² + E + C_x ≥ (2S_x − k(0))‖g‖²` on every window. -/
@[blueprint "thm:thesis-levyenergy-weilform-eq-ground-state"]
theorem weilForm_eq_ground_state {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g ^ 2 + levyEnergy g + combEnergy x g
      + (archKernel 0 - 2 * combMass x) * (∫ w, g w ^ 2) := by p2m_exact_reverting @P2MW.S_RH_Thesis_LevyEnergy_weilForm_eq_ground_state.solution

end

end RH.Thesis.LevyEnergy
