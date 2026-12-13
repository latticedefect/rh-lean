-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: FrobBridge) :: RH.GluedGenus.under_primeBelow
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean; laid out at the pin as module Plans.Dec12.FrobBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_under_primeBelow
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U67_FrobBridge
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

/-- The prime below a place over `v` lies over the rational prime `v.q`. -/
@[blueprint "thm:rh-gluedgenus-under-primebelow"]
theorem under_primeBelow {A : ValuationSubring Ω} {v : FinPlace ℚ} (hA : IsPlaceOver A v) (hp : v.q.Prime) :
    (primeBelow A).under ℤ = Ideal.span {(v.q : ℤ)} := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_under_primeBelow.solution

end

end RH.GluedGenus
