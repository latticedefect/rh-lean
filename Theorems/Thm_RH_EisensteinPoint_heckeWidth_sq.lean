-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.heckeWidth_sq
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_heckeWidth_sq
import Definitions.Def_RH_Rung_EisensteinPoint
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.EisensteinPoint

section
open Complex

/-- The square of `2 cos(π/q)` is `ladderS q`. Proof path: the rung route; the triangle ladder's rungs are the squared cusp widths of the Hecke triangle groups. -/
@[blueprint "thm:rh-eisensteinpoint-heckewidth-sq"]
theorem heckeWidth_sq (q : ℕ) : heckeWidth q ^ 2 = RH.HornWick.Cusp.ladderS q := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_heckeWidth_sq.solution

end

end RH.EisensteinPoint
