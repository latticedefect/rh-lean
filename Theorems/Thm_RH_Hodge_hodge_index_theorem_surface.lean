-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.hodge_index_theorem_surface
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_hodge_index_theorem_surface
import Definitions.Def_RH_Tower_Hodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}
variable {S : SeshadriSurface LB}

/-- Hodge index theorem for surfaces (numerical form): for an abstract SeshadriSurface S satisfying SeshadriFacts S and HasDuals S, for ample H: selfIntersection H > 0; D.H = 0 implies D^2 <= 0; D^2 H^2 <= (D.H)^2; and D.H = 0 with D^2 = 0 implies D.E = 0 for all E. -/
@[blueprint "thm:rh-hodge-hodge-index-theorem-surface"]
theorem hodge_index_theorem_surface (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H) :
    0 < S.selfIntersection H ∧
      (∀ D, S.mixedEuler H D = 0 → S.selfIntersection D ≤ 0) ∧
      (∀ D, S.selfIntersection D * S.selfIntersection H ≤ S.mixedEuler H D ^ 2) ∧
      (∀ D, S.mixedEuler H D = 0 → S.selfIntersection D = 0 → ∀ E, S.mixedEuler D E = 0) := by p2m_exact_reverting @P2MW.S_RH_Hodge_hodge_index_theorem_surface.solution

end

end RH.Hodge
