-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Invariance.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Invariance) :: RH.GluedGenus.eq_of_frob_galE
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Invariance.lean; laid out at the pin as module Plans.Dec12.Invariance = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_eq_of_frob_galE
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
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

/-- **Chebotarev inside `Gal(ℚ̄/ℚ(√-D))`.** Two continuous functions on it, into a Hausdorff space, that agree at every
Frobenius element at the primes outside a finite set agree everywhere. -/
@[blueprint "thm:rh-gluedgenus-eq-of-frob-gale"]
theorem eq_of_frob_galE {X : Type*} [TopologicalSpace X] [T2Space X] {D : ℕ} {f₁ f₂ : galE D → X}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ S → ∀ σ : galE D, IsFrobeniusAt σ p → f₁ σ = f₂ σ) : f₁ = f₂ := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_eq_of_frob_galE.solution

end

end RH.GluedGenus
