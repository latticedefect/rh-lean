-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.numTrivial_of_perp_sq_zero
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_numTrivial_of_perp_sq_zero
import Definitions.Def_RH_Tower_Hodge
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}
variable {S : SeshadriSurface LB}

/-- For an abstract SeshadriSurface S satisfying SeshadriFacts S and HasDuals S, if H is ample, mixedEuler H D = 0 and selfIntersection D = 0, then mixedEuler D E = 0 for every E. -/
@[blueprint "thm:rh-hodge-numtrivial-of-perp-sq-zero"]
theorem numTrivial_of_perp_sq_zero (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H)
    (D : LB) (hDH : S.mixedEuler H D = 0) (hDD : S.selfIntersection D = 0) (E : LB) :
    S.mixedEuler D E = 0 := by p2m_exact_reverting @P2MW.S_RH_Hodge_numTrivial_of_perp_sq_zero.solution

end

end RH.Hodge
