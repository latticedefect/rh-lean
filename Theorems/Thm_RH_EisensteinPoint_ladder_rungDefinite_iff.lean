-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.ladder_rungDefinite_iff
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_ladder_rungDefinite_iff
import Definitions.Def_RH_Rung_EisensteinPoint
import Definitions.Def_RH_Triangle_FoldOrbits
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
open Complex RH.FoldOrbits

/-- The order-`n` rung is definite exactly when `eisL (cos²(π/n))` has no zero on the line `½ + it`. Proof path: the rung route; definiteness at a triangle corner as a statement about the Eisenstein `L`-function. -/
@[blueprint "thm:rh-eisensteinpoint-ladder-rungdefinite-iff"]
theorem ladder_rungDefinite_iff (n : ℕ) :
    RungDefinite (RH.HornWick.Cusp.ladderS n) ↔
      ∀ t : ℝ, eisL ((Real.cos (Real.pi / n) ^ 2 : ℝ) : ℂ) (1 / 2 + t * I) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_ladder_rungDefinite_iff.solution

end

end RH.EisensteinPoint
