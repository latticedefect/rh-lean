-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer) :: RH.GluedGenus.globalHolonomy_of_unitary
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean; laid out at the pin as module Plans.Dec12.UnitaryTransfer = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_globalHolonomy_of_unitary
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic

namespace RH.GluedGenus

section
open Polynomial

/-- **The holonomy of the genus from the unitary side.** A transfer to a unitary genus with grh-compact's theorem over
every imaginary quadratic field gives `GlobalHolonomy`, given the descent. -/
@[blueprint "thm:rh-gluedgenus-globalholonomy-of-unitary"]
theorem globalHolonomy_of_unitary (ℓ : ℕ) [Fact ℓ.Prime] (G : GluedGenus) (hdesc : QuadraticDescent G.rank ℓ)
    (h : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer G U ∧ UnitaryHolonomyAt ℓ U) :
    GlobalHolonomy G := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_globalHolonomy_of_unitary.solution

end

end RH.GluedGenus
