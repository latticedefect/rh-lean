-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.rungM_eq_eisL
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_rungM_eq_eisL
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

/-- The rung function at `w` is `eisL (D/4)` at `w − D/4 + ½`: `ζ(w) ζ(w − D/2 + 1) = eisL (D/4) (w − D/4 + ½)` with `eisL s w = ζ(w + s − ½) ζ(w − s + ½)`. Proof path: the rung route; rung `D` read as the point `s = D/4` of the Eisenstein `L`-function, the rung's midline `Re w = D/4` on its central line `Re = ½`. -/
@[blueprint "thm:rh-eisensteinpoint-rungm-eq-eisl"]
theorem rungM_eq_eisL (D : ℝ) (w : ℂ) : rungM D w = eisL ((D : ℂ) / 4) (w - (D : ℂ) / 4 + 1 / 2) := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_rungM_eq_eisL.solution

end

end RH.EisensteinPoint
