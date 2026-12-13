-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.e8_double_sum
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_e8_double_sum
import Definitions.Def_U64_Designs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs

namespace RH.GluedGenus

section
open Finset

/-- The double sum of any function of the inner product over the E8 roots, by the inner-product counts. -/
@[blueprint "thm:rh-gluedgenus-e8-double-sum"]
theorem e8_double_sum (F : ℚ → ℚ) :
    ∑ x ∈ e8Roots, ∑ y ∈ e8Roots, F (x ⬝ᵥ y) =
      240 * (F 2 + 56 * F 1 + 126 * F 0 + 56 * F (-1) + F (-2)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_e8_double_sum.solution

end

end RH.GluedGenus
