-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer) :: RH.GluedGenus.globalHolonomy_rank16_of_unitary
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean; laid out at the pin as module Plans.Dec12.UnitaryTransfer = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_globalHolonomy_rank16_of_unitary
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

/-- **The door for rank 16**: given the transfer and grh-compact's theorem over every imaginary quadratic field for the
rank-16 genus (its odd-prime gluing `nbrOdd`), `GlobalHolonomy` follows, given the descent. -/
@[blueprint "thm:rh-gluedgenus-globalholonomy-rank16-of-unitary"]
theorem globalHolonomy_rank16_of_unitary (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hdesc : QuadraticDescent 16 ℓ)
    (h : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomyAt ℓ U) :
    GlobalHolonomy (rank16 nbrOdd) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_globalHolonomy_rank16_of_unitary.solution

end

end RH.GluedGenus
