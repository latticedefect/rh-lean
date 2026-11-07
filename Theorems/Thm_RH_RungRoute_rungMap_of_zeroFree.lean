-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.rungMap_of_zeroFree
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_rungMap_of_zeroFree
import Definitions.Def_RH_Rung_RungMap
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- If every zero of `ξ` has real part at most `D/4`, there is a map at rung `D`. Proof path: the rung route through Lagarias's criterion; the converse of `zeroFree_of_rungMap`, so the map at rung `D` is equivalent to the zero-free region `Re s > D/4`. -/
@[blueprint "thm:rh-rungroute-rungmap-of-zerofree"]
theorem rungMap_of_zeroFree {D : ℝ} (h : ∀ u : XiZeros, u.val.re ≤ D / 4) : RungMap D := by p2m_exact_reverting @P2MW.S_RH_RungRoute_rungMap_of_zeroFree.solution

end

end RH.RungRoute
