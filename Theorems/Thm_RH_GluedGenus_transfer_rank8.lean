-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer) :: RH.GluedGenus.transfer_rank8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean; laid out at the pin as module Plans.Dec12.UnitaryTransfer = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_transfer_rank8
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

/-- **Transfer and grh-compact's theorem for E8.** Over every imaginary quadratic field there is a unitary genus datum
(`unitaryE8`) to which the gluing of `E8` transfers and whose eigen-systems have Galois representations of
`Gal(ℚ̄/ℚ(√-D))` at `ℓ`: the cyclotomic representation `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` restricted to `Gal(ℚ̄/ℚ(√-D))`. -/
@[blueprint "thm:rh-gluedgenus-transfer-rank8"]
theorem transfer_rank8 (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (_hD : Squarefree D) (_hD0 : 0 < D) :
    ∃ U : UnitaryGenus D, UnitaryTransfer rank8 U ∧ UnitaryHolonomyAt ℓ U := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_transfer_rank8.solution

end

end RH.GluedGenus
