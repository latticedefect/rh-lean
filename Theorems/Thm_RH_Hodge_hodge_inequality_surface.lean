-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.hodge_inequality_surface
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_hodge_inequality_surface
import Definitions.Def_RH_Tower_Hodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}
variable {S : SeshadriSurface LB}

/-- Hodge inequality: for an abstract SeshadriSurface S satisfying SeshadriFacts S and HasDuals S, for ample H and any M, selfIntersection M * selfIntersection H <= (mixedEuler H M)^2. -/
@[blueprint "thm:rh-hodge-hodge-inequality-surface"]
theorem hodge_inequality_surface (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H)
    (M : LB) : S.selfIntersection M * S.selfIntersection H ≤ S.mixedEuler H M ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Hodge_hodge_inequality_surface.solution

end

end RH.Hodge
