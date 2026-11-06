-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean@8d421c36 (whole file; commit 8d421c36, fibre masses: the sum over a fibre of 1/|Gamma cap U'^g| is [U:U']/|Gamma cap U^x|) :: RH.FLTLaws.sum_inv_card_stabilizer
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean; laid out at the pin as module Plans.Nov06.FibreMass = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_sum_inv_card_stabilizer
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Defs

namespace RH.FLTLaws

section

/-- **The mass formula for a finite group action**: `Σ_{orbits} 1/|Stab| = |X| / |H|`. -/
@[blueprint "thm:rh-fltlaws-sum-inv-card-stabilizer"]
theorem sum_inv_card_stabilizer (H X : Type*) [Group H] [MulAction H X] [Fintype H] [Fintype X]
    [Fintype (Quotient (MulAction.orbitRel H X))] [∀ x : X, Fintype (MulAction.stabilizer H x)] :
    ∑ ω : Quotient (MulAction.orbitRel H X), (1 : ℚ) / Fintype.card (MulAction.stabilizer H ω.out)
      = Fintype.card X / Fintype.card H := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_sum_inv_card_stabilizer.solution

end

end RH.FLTLaws
