-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Xi.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xi_zeroCount
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Xi.lean; laid out at the pin as module Plans.Nov01.Xi = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xi_zeroCount
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Basic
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

/-- Step 2, closed form (fires once `xi_growth` lands). -/
@[blueprint "thm:thesis-xi-xi-zerocount"]
theorem xi_zeroCount :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xi_zeroCount.solution

end

end RH.Thesis.Xi
