-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.summable_conj_hadamard
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_summable_conj_hadamard
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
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

/-- The conjugate Hadamard series `Σ_ρ conj (m_ρ (1/(t−ρ) + 1/ρ))` is summable when `ξ t ≠ 0`. Proof path: the rung route through Lagarias's criterion; the conjugate half of the rung kernel numerator. -/
@[blueprint "thm:rh-rungroute-summable-conj-hadamard"]
theorem summable_conj_hadamard {t : ℂ} (ht : xi t ≠ 0) :
    Summable (fun u : XiZeros =>
      starRingEnd ℂ ((xiDivisor u.val : ℂ) * (1 / (t - u.val) + 1 / u.val))) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_summable_conj_hadamard.solution

end

end RH.RungRoute
