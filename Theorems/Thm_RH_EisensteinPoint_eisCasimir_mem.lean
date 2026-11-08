-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.eisCasimir_mem
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_eisCasimir_mem
import Definitions.Def_RH_Rung_EisensteinPoint
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EisensteinPoint

section
open Complex

/-- For `D ∈ (2, 4]` the Casimir `(D/4)(1 − D/4)` lies in `[0, ¼)`. Proof path: the rung route; the rungs are the complementary-series points between the photon and `s = ½`. -/
@[blueprint "thm:rh-eisensteinpoint-eiscasimir-mem"]
theorem eisCasimir_mem {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) : 0 ≤ eisCasimir D ∧ eisCasimir D < 1 / 4 := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_eisCasimir_mem.solution

end

end RH.EisensteinPoint
