-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.hodge_index_surface
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_hodge_index_surface
import Definitions.Def_RH_Tower_Hodge
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}
variable {S : SeshadriSurface LB}

/-- Hodge index theorem for surfaces: for an abstract SeshadriSurface S satisfying SeshadriFacts S and HasDuals S, if H is ample and mixedEuler H M = 0 then selfIntersection M <= 0. -/
@[blueprint "thm:rh-hodge-hodge-index-surface"]
theorem hodge_index_surface (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H)
    (M : LB) (hM : S.mixedEuler H M = 0) : S.selfIntersection M ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_Hodge_hodge_index_surface.solution

end

end RH.Hodge
