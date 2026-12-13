-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.eq_of_frob_open
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_eq_of_frob_open
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Separation.Hausdorff

namespace RH.GluedGenus

section

/-- **Chebotarev on an open subgroup** of `Gal(ℚ̄/ℚ)`: two continuous functions on it, into a Hausdorff space, that agree
at its Frobenius elements outside a finite set agree everywhere. -/
@[blueprint "thm:rh-gluedgenus-eq-of-frob-open"]
theorem eq_of_frob_open {X : Type*} [TopologicalSpace X] [T2Space X] {U : Subgroup (Field.absoluteGaloisGroup ℚ)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup ℚ))) {f₁ f₂ : U → X}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ S → ∀ σ : U, IsFrobeniusAt σ p → f₁ σ = f₂ σ) : f₁ = f₂ := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_eq_of_frob_open.solution

end

end RH.GluedGenus
