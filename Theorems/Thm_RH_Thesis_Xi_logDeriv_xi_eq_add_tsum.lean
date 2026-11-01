-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Hadamard.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.logDeriv_xi_eq_add_tsum
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean; laid out at the pin as module Plans.Nov01.Hadamard = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_logDeriv_xi_eq_add_tsum
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Xi

section
open Complex
open Metric

/-- **Step 4′ — the log-derivative form** (what the explicit formula on
windows consumes): away from the zeros,
`ξ′/ξ(s) = B + Σ_ρ m_ρ·(1/(s−ρ) + 1/ρ)`. Fill route: Mathlib's
`logDeriv_tprod_eq_tsum` at S3b, plus the per-factor computation
`logDeriv (E₁(·/ρ)^m) s = m·(1/(s−ρ) + 1/ρ)`. -/
@[blueprint "thm:thesis-xi-logderiv-xi-eq-add-tsum"]
theorem logDeriv_xi_eq_add_tsum :
    ∃ B : ℂ, ∀ s : ℂ, xi s ≠ 0 →
      logDeriv xi s
        = B + ∑' u : XiZeros,
            ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_logDeriv_xi_eq_add_tsum.solution

end

end RH.Thesis.Xi
