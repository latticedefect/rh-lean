-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.summable_norm_cay_sq
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_summable_norm_cay_sq
import Definitions.Def_RH_Rung_RungMap
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- For `Re a > 0`, `Σ_n ‖cay a n‖²` is summable. Proof path: the rung route through Lagarias's criterion; the Cayley coordinates lie in `ℓ²`. -/
@[blueprint "thm:rh-rungroute-summable-norm-cay-sq"]
theorem summable_norm_cay_sq {a : ℂ} (ha : 0 < a.re) : Summable (fun n => ‖cay a n‖ ^ 2) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_summable_norm_cay_sq.solution

end

end RH.RungRoute
