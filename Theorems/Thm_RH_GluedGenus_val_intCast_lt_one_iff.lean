-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: FrobBridge) :: RH.GluedGenus.val_intCast_lt_one_iff
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean; laid out at the pin as module Plans.Dec12.FrobBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_val_intCast_lt_one_iff
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

/-- A place `A` of `Ω` over the prime `v` of `ℚ` (their `IsPlaceOver`): an integer `n` has `A`-value `< 1` exactly when it
lies in `v`. -/
@[blueprint "thm:rh-gluedgenus-val-intcast-lt-one-iff"]
theorem val_intCast_lt_one_iff {A : ValuationSubring Ω} {v : FinPlace ℚ} (hA : IsPlaceOver A v) (n : ℤ) :
    A.valuation (n : Ω) < 1 ↔ (n : 𝓞 ℚ) ∈ v.asIdeal := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_val_intCast_lt_one_iff.solution

end

end RH.GluedGenus
