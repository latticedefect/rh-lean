-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.halve_dot
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_halve_dot
import Definitions.Def_U64_Designs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs

namespace RH.GluedGenus

section
open Finset

@[blueprint "thm:rh-gluedgenus-halve-dot"]
theorem halve_dot (x y : Fin 8 → ℤ) : halve x ⬝ᵥ halve y = ((∑ i, x i * y i : ℤ) : ℚ) / 4 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_halve_dot.solution

end

end RH.GluedGenus
