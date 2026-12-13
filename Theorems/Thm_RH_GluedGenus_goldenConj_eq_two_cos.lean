-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Chirality.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Chirality) :: RH.GluedGenus.goldenConj_eq_two_cos
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Chirality.lean; laid out at the pin as module Plans.Dec12.Chirality = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_goldenConj_eq_two_cos
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GluedGenus

section
open Real

/-- **The other chirality on the circle**: `ψ = 2cos(3π/5)`. With `φ = 2cos(π/5)`
(`RH.PhaseIndependence.goldenRatio_eq_two_cos`) the two chiralities are `2cos` at `π/5` and `3π/5`. -/
@[blueprint "thm:rh-gluedgenus-goldenconj-eq-two-cos"]
theorem goldenConj_eq_two_cos : goldenConj = 2 * cos (3 * π / 5) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_goldenConj_eq_two_cos.solution

end

end RH.GluedGenus
