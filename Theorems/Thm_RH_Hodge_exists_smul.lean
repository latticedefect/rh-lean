-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.exists_smul
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_exists_smul
import Definitions.Def_RH_Tower_Hodge
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}
variable {S : SeshadriSurface LB}

/-- With SeshadriFacts and HasDuals, for any integer a and bundle U there is a bundle N with mixedEuler P N = a * mixedEuler P U for all P. -/
@[blueprint "thm:rh-hodge-exists-smul"]
theorem exists_smul (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H) (U : LB)
    (a : ℤ) : ∃ N, ∀ P, S.mixedEuler P N = a * S.mixedEuler P U := by p2m_exact_reverting @P2MW.S_RH_Hodge_exists_smul.solution

end

end RH.Hodge
