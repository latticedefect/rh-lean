-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Chirality.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Chirality) :: RH.GluedGenus.golden_swap
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Chirality.lean; laid out at the pin as module Plans.Dec12.Chirality = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_golden_swap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GluedGenus

section
open Real

/-- **The swap.** `φ + ψ = 1`, `φψ = −1`, `ψ = −φ⁻¹`, and `φ − ψ = √5`: the two roots differ by the sign of `√5`. -/
@[blueprint "thm:rh-gluedgenus-golden-swap"]
theorem golden_swap : goldenRatio + goldenConj = 1 ∧ goldenRatio * goldenConj = -1 ∧
    goldenConj = -goldenRatio⁻¹ ∧ goldenRatio - goldenConj = √5 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_golden_swap.solution

end

end RH.GluedGenus
