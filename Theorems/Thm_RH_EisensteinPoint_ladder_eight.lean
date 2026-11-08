-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.ladder_eight
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_ladder_eight
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EisensteinPoint

section
open Complex

/-- The order-8 rung is `2 + √2`. Proof path: the rung route; the `(2, 3, 8)` corner of the ladder. -/
@[blueprint "thm:rh-eisensteinpoint-ladder-eight"]
theorem ladder_eight : RH.HornWick.Cusp.ladderS 8 = 2 + Real.sqrt 2 := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_ladder_eight.solution

end

end RH.EisensteinPoint
