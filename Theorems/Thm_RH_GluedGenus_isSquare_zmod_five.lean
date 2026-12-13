-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Chirality.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Chirality) :: RH.GluedGenus.isSquare_zmod_five
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Chirality.lean; laid out at the pin as module Plans.Dec12.Chirality = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_isSquare_zmod_five
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs

namespace RH.GluedGenus

section
open Real

/-- The squares of `ZMod 5` are `0, 1, 4`. -/
@[blueprint "thm:rh-gluedgenus-issquare-zmod-five"]
theorem isSquare_zmod_five (a : ZMod 5) : IsSquare a ↔ a = 0 ∨ a = 1 ∨ a = 4 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_isSquare_zmod_five.solution

end

end RH.GluedGenus
