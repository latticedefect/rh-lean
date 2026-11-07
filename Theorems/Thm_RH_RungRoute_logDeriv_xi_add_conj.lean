-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.logDeriv_xi_add_conj
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_logDeriv_xi_add_conj
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- For `ξ s, ξ t ≠ 0`, `ξ'/ξ(s) + conj (ξ'/ξ(t)) = Σ_ρ m_ρ (1/(s−ρ) + conj (1/(t−ρ)))`. Proof path: the rung route through Lagarias's criterion; the numerator of the rung kernel as a sum over the zeros. -/
@[blueprint "thm:rh-rungroute-logderiv-xi-add-conj"]
theorem logDeriv_xi_add_conj {s t : ℂ} (hs : xi s ≠ 0) (ht : xi t ≠ 0) :
    logDeriv xi s + starRingEnd ℂ (logDeriv xi t) =
      ∑' u : XiZeros, (xiDivisor u.val : ℂ) * (1 / (s - u.val) + starRingEnd ℂ (1 / (t - u.val))) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_logDeriv_xi_add_conj.solution

end

end RH.RungRoute
