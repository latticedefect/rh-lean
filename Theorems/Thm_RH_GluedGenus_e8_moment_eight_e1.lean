-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.e8_moment_eight_e1
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_e8_moment_eight_e1
import Definitions.Def_U64_Designs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs

namespace RH.GluedGenus

section
open Finset

/-- `∑_{roots} x₁⁸ = 57/2`: 28 roots `±e₁ ± eⱼ` give 1 each, the 128 roots `(±½)⁸` give `1/256` each. -/
@[blueprint "thm:rh-gluedgenus-e8-moment-eight-e1"]
theorem e8_moment_eight_e1 : ∑ x ∈ e8Roots, (x ⬝ᵥ Pi.single 0 1) ^ 8 = 57 / 2 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_e8_moment_eight_e1.solution

end

end RH.GluedGenus
