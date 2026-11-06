-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.hodge_two_classes_surface
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_hodge_two_classes_surface
import Definitions.Def_RH_Tower_Hodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}
variable {S : SeshadriSurface LB}

/-- For an abstract SeshadriSurface S satisfying SeshadriFacts S and HasDuals S, for ample H and bundles U, W there are integers a, b, not both zero, with a^2 U.U + 2ab U.W + b^2 W.W <= 0. -/
@[blueprint "thm:rh-hodge-hodge-two-classes-surface"]
theorem hodge_two_classes_surface (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H)
    (U W : LB) : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      a ^ 2 * S.selfIntersection U + 2 * a * b * S.mixedEuler U W + b ^ 2 * S.selfIntersection W ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_Hodge_hodge_two_classes_surface.solution

end

end RH.Hodge
