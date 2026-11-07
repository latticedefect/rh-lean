-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.xiDivisor_nonneg
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_xiDivisor_nonneg
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- `0 ≤ m_ρ` for a zero `ρ` of `ξ`. Proof path: the rung route through Lagarias's criterion; the square roots of the multiplicities in the map at rung `D`. -/
@[blueprint "thm:rh-rungroute-xidivisor-nonneg"]
theorem xiDivisor_nonneg (u : XiZeros) : (0 : ℝ) ≤ xiDivisor u.val := by p2m_exact_reverting @P2MW.S_RH_RungRoute_xiDivisor_nonneg.solution

end

end RH.RungRoute
