-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: FrobBridge) :: RH.GluedGenus.isFrobeniusAt_of_isFrob
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean; laid out at the pin as module Plans.Dec12.FrobBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_isFrobeniusAt_of_isFrob
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U65_FrobBridge
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

/-- **The bridge.** A Frobenius element at a place `A` of `Ω` over the prime `v` of `ℚ`, in grh-compact's valuation-ring
form `IsFrob`, is an arithmetic Frobenius element at `v.q` in ours (`IsFrobeniusAt`: Mathlib's `IsArithFrobAt` on the
algebraic integers), at the prime of algebraic integers below `A`. On the proof path it lets grh-compact's Chebotarev
produce our Frobenius elements, for the descent hypothesis of the holonomy. -/
@[blueprint "thm:rh-gluedgenus-isfrobeniusat-of-isfrob"]
theorem isFrobeniusAt_of_isFrob {A : ValuationSubring Ω} {v : FinPlace ℚ} (hA : IsPlaceOver A v) (hp : v.q.Prime)
    {σ : Ω ≃ₐ[ℚ] Ω} (hσ : IsFrob A v.q σ) : IsFrobeniusAt (toAbs σ) v.q := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_isFrobeniusAt_of_isFrob.solution

end

end RH.GluedGenus
