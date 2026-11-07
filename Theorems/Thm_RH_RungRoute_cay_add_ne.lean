-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.cay_add_ne
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_cay_add_ne
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.RungRoute

noncomputable section
open Complex

/-- For `Re s > θ`, `s − θ + 1 ≠ 0`. Proof path: the rung route through Lagarias's criterion; the Cayley image of the half-plane is defined. -/
@[blueprint "thm:rh-rungroute-cay-add-ne"]
theorem cay_add_ne (θ : ℝ) {s : ℂ} (hs : θ < s.re) : s - θ + 1 ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_RungRoute_cay_add_ne.solution

end

end RH.RungRoute
