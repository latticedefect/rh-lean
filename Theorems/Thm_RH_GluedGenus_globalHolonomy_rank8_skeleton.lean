-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer) :: RH.GluedGenus.globalHolonomy_rank8_skeleton
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean; laid out at the pin as module Plans.Dec12.UnitaryTransfer = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_globalHolonomy_rank8_skeleton
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic

namespace RH.GluedGenus

section
open Polynomial

/-- **The skeleton run for E8**: `GlobalHolonomy rank8` through `transfer_rank8`, given the descent at `ℓ`. (Without the
descent it is `globalHolonomy_rank8`.) -/
@[blueprint "thm:rh-gluedgenus-globalholonomy-rank8-skeleton"]
theorem globalHolonomy_rank8_skeleton (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent 8 ℓ) :
    GlobalHolonomy rank8 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_globalHolonomy_rank8_skeleton.solution

end

end RH.GluedGenus
