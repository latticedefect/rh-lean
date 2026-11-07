-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.one_sub_cay
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_one_sub_cay
import Definitions.Def_RH_Rung_RungMap
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- For `Re s > θ`, `1 − cayD θ s = 2/(s − θ + 1)`. Proof path: the rung route through Lagarias's criterion; the factor `1 − z` of the operator doors. -/
@[blueprint "thm:rh-rungroute-one-sub-cay"]
theorem one_sub_cay (θ : ℝ) {s : ℂ} (hs : θ < s.re) : 1 - cayD θ s = 2 / (s - θ + 1) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_one_sub_cay.solution

end

end RH.RungRoute
