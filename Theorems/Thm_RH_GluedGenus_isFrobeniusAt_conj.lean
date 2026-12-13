-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Invariance.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Invariance) :: RH.GluedGenus.isFrobeniusAt_conj
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Invariance.lean; laid out at the pin as module Plans.Dec12.Invariance = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_isFrobeniusAt_conj
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup

namespace RH.GluedGenus

section

/-- **A conjugate of a Frobenius element is a Frobenius element at the same prime.** If `σ` is a Frobenius element at
`p` at the prime `Q` of the algebraic integers, `g σ g⁻¹` is one at the prime `g(Q)`. -/
@[blueprint "thm:rh-gluedgenus-isfrobeniusat-conj"]
theorem isFrobeniusAt_conj {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hσ : IsFrobeniusAt σ p)
    (g : Field.absoluteGaloisGroup ℚ) : IsFrobeniusAt (g * σ * g⁻¹) p := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_isFrobeniusAt_conj.solution

end

end RH.GluedGenus
