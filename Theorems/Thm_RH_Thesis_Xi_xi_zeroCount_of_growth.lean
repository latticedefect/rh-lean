-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Xi.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xi_zeroCount_of_growth
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Xi.lean; laid out at the pin as module Plans.Nov01.Xi = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xi_zeroCount_of_growth
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Xi

section
open Complex

/-- **Step 2 — the zero count from Jensen**: given the growth bound,
the divisor of ξ on the ball of radius R sums to `O(R log R)`.
Stated hypothesis-form so it composes with `xi_growth` and is provable
now from `MeromorphicOn.circleAverage_log_norm` alone: Jensen turns the
circle average of `log ‖ξ‖` (≤ C·2R·log(2R) by growth at radius 2R)
against `ξ(0) = ½` into the divisor sum weighted by `log(2R/‖u‖) ≥ log 2`
on `‖u‖ ≤ R`. -/
@[blueprint "thm:thesis-xi-xi-zerocount-of-growth"]
theorem xi_zeroCount_of_growth
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖xi s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xi_zeroCount_of_growth.solution

end

end RH.Thesis.Xi
