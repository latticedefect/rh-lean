-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer) :: RH.GluedGenus.holonomyOver_of_transfer
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean; laid out at the pin as module Plans.Dec12.UnitaryTransfer = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_holonomyOver_of_transfer
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic

namespace RH.GluedGenus

section
open Polynomial

/-- **Transfer and grh-compact's theorem give the holonomy over each imaginary quadratic field.** -/
@[blueprint "thm:rh-gluedgenus-holonomyover-of-transfer"]
theorem holonomyOver_of_transfer (ℓ : ℕ) [Fact ℓ.Prime] (G : GluedGenus) {D : ℕ} (U : UnitaryGenus D)
    (hT : UnitaryTransfer G U) (hU : UnitaryHolonomyAt ℓ U) :
    ∀ f a, IsHeckeEigen G f a → HasGaloisRepOverAt ℓ D G.rank a := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_holonomyOver_of_transfer.solution

end

end RH.GluedGenus
