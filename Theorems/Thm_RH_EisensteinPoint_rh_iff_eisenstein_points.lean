-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.rh_iff_eisenstein_points
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinPoint_rh_iff_eisenstein_points
import Definitions.Def_RH_Rung_EisensteinPoint
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.EisensteinPoint

section
open Complex

/-- RH holds exactly when, for every `D ∈ (2, 4]`, `eisL (D/4)` has no zero on the line `½ + it`. Proof path: the rung route; RH as a statement about the Eisenstein points `s = D/4`, through `rh_of_rungDefinite` and `rungDefinite_of_rh`. -/
@[blueprint "thm:rh-eisensteinpoint-rh-iff-eisenstein-points"]
theorem rh_iff_eisenstein_points :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → D ≤ 4 → ∀ t : ℝ, eisL ((D : ℂ) / 4) (1 / 2 + t * I) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_EisensteinPoint_rh_iff_eisenstein_points.solution

end

end RH.EisensteinPoint
