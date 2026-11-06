-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.self_of_combo
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_self_of_combo
import Definitions.Def_RH_Tower_Hodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}
variable {S : SeshadriSurface LB}

/-- If N realises a U + b W numerically (mixedEuler P N = a mixedEuler P U + b mixedEuler P W for all P), then selfIntersection N = a^2 U.U + 2ab U.W + b^2 W.W. -/
@[blueprint "thm:rh-hodge-self-of-combo"]
theorem self_of_combo (hS : SeshadriFacts S) {U W N : LB} {a b : ℤ}
    (hN : ∀ P, S.mixedEuler P N = a * S.mixedEuler P U + b * S.mixedEuler P W) :
    S.selfIntersection N = a ^ 2 * S.selfIntersection U + 2 * a * b * S.mixedEuler U W +
      b ^ 2 * S.selfIntersection W := by p2m_exact_reverting @P2MW.S_RH_Hodge_self_of_combo.solution

end

end RH.Hodge
