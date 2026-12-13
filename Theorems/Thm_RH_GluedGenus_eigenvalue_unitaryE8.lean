-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer) :: RH.GluedGenus.eigenvalue_unitaryE8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean; laid out at the pin as module Plans.Dec12.UnitaryTransfer = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_eigenvalue_unitaryE8
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Defs

namespace RH.GluedGenus

section
open Polynomial

/-- An eigen-system of `unitaryE8` has eigenvalue `e8Neighbours p` at every prime `p` split in `ℚ(√-D)`. -/
@[blueprint "thm:rh-gluedgenus-eigenvalue-unitarye8"]
theorem eigenvalue_unitaryE8 {D : ℕ} {g : (unitaryE8 D).κ → ℚ} {b : ℕ → ℚ} (h : IsUnitaryEigen (unitaryE8 D) g b)
    {p : ℕ} (hp : p.Prime) (hs : SplitsIn D p) : b p = e8Neighbours p := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_eigenvalue_unitaryE8.solution

end

end RH.GluedGenus
