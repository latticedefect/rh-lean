-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.eisCasimir_two
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_eisCasimir_two
import Definitions.Def_RH_Rung_EisensteinPoint
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EisensteinPoint

section
open Complex

/-- At rung 2 the Casimir `(D/4)(1 − D/4)` is `¼`. Proof path: the rung route; rung 2 is the point `s = ½`. -/
@[blueprint "thm:rh-eisensteinpoint-eiscasimir-two"]
theorem eisCasimir_two : eisCasimir 2 = 1 / 4 := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_eisCasimir_two.solution

end

end RH.EisensteinPoint
