-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.tsum_divisor_inv_add_conj
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_tsum_divisor_inv_add_conj
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- `Σ_ρ m_ρ (1/ρ + conj (1/ρ)) = 2 Σ_ρ m_ρ Re ρ / ‖ρ‖²`. Proof path: the rung route through Lagarias's criterion; the constant term split off the rung kernel numerator. -/
@[blueprint "thm:rh-rungroute-tsum-divisor-inv-add-conj"]
theorem tsum_divisor_inv_add_conj :
    ∑' u : XiZeros, (xiDivisor u.val : ℂ) * (1 / u.val + starRingEnd ℂ (1 / u.val)) =
      ((2 * ∑' u : XiZeros, (xiDivisor u.val : ℝ) * (u.val.re / ‖u.val‖ ^ 2) : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_tsum_divisor_inv_add_conj.solution

end

end RH.RungRoute
