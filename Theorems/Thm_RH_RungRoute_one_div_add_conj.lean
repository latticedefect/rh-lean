-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.one_div_add_conj
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_one_div_add_conj
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.RungRoute

noncomputable section
open Complex

/-- `1/z + conj (1/z) = 2 Re z / ‖z‖²`. Proof path: the rung route through Lagarias's criterion; the real part of `1/ρ` in the rung kernel. -/
@[blueprint "thm:rh-rungroute-one-div-add-conj"]
theorem one_div_add_conj (z : ℂ) :
    1 / z + starRingEnd ℂ (1 / z) = ((2 * (z.re / ‖z‖ ^ 2) : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_one_div_add_conj.solution

end

end RH.RungRoute
