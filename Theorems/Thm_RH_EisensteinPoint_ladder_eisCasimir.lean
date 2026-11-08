-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.ladder_eisCasimir
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_ladder_eisCasimir
import Definitions.Def_RH_Rung_EisensteinPoint
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EisensteinPoint

section
open Complex

/-- The Casimir of the order-`n` rung is `sin²(2π/n)/4`. Proof path: the rung route; the Casimir at each triangle corner. -/
@[blueprint "thm:rh-eisensteinpoint-ladder-eiscasimir"]
theorem ladder_eisCasimir (n : ℕ) :
    eisCasimir (RH.HornWick.Cusp.ladderS n) = Real.sin (2 * (Real.pi / n)) ^ 2 / 4 := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_ladder_eisCasimir.solution

end

end RH.EisensteinPoint
