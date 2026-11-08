-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.rungDefinite_iff_eisL
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_rungDefinite_iff_eisL
import Definitions.Def_RH_Rung_EisensteinPoint
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EisensteinPoint

section
open Complex RH.FoldOrbits

/-- Rung `D` is definite exactly when `eisL (D/4)` has no zero on the line `½ + it`. Proof path: the rung route; definiteness of a rung as the absence of zeros of the Eisenstein `L`-function at `s = D/4` on its central line. -/
@[blueprint "thm:rh-eisensteinpoint-rungdefinite-iff-eisl"]
theorem rungDefinite_iff_eisL (D : ℝ) :
    RungDefinite D ↔ ∀ t : ℝ, eisL ((D : ℂ) / 4) (1 / 2 + t * I) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_rungDefinite_iff_eisL.solution

end

end RH.EisensteinPoint
