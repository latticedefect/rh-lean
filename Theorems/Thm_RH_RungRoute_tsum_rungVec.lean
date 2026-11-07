-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.tsum_rungVec
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_tsum_rungVec
import Definitions.Def_RH_Rung_RungMap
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

/-- If every zero has real part at most `θ`, `Re s, Re t > θ`, `ξ s, ξ t ≠ 0` and `Σ_i rungVec θ s i · conj (rungVec θ t i)` is summable, then its sum is `(ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − 2θ)`. Proof path: the rung route through Lagarias's criterion; the Gram kernel of the map at rung `D` is the rung kernel. -/
@[blueprint "thm:rh-rungroute-tsum-rungvec"]
theorem tsum_rungVec {θ : ℝ} (hθ : ∀ u : XiZeros, u.val.re ≤ θ) {s t : ℂ} (hs : θ < s.re)
    (ht : θ < t.re) (hxs : xi s ≠ 0) (hxt : xi t ≠ 0)
    (hsum : Summable fun i => rungVec θ s i * starRingEnd ℂ (rungVec θ t i)) :
    ∑' i, rungVec θ s i * starRingEnd ℂ (rungVec θ t i) =
      (logDeriv xi s + starRingEnd ℂ (logDeriv xi t)) / (s + starRingEnd ℂ t - 2 * (θ : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_tsum_rungVec.solution

end

end RH.RungRoute
