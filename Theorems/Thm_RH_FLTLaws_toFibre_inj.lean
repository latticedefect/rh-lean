-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean@8d421c36 (whole file; commit 8d421c36, fibre masses: the sum over a fibre of 1/|Gamma cap U'^g| is [U:U']/|Gamma cap U^x|) :: RH.FLTLaws.toFibre_inj
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean; laid out at the pin as module Plans.Nov06.FibreMass = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_toFibre_inj
import Definitions.Def_RH_FibreMass
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Quotient
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Order.Defs.PartialOrder

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- `toFibre` separates `Hx`-orbits. -/
@[blueprint "thm:rh-fltlaws-tofibre-inj"]
theorem toFibre_inj (hUU : U' ≤ U) (u1 u2 : U) (h : toFibre Γ U' U x u1 = toFibre Γ U' U x u2) :
    ∃ g : Hx Γ U x, g • (u1 : U ⧸ U'.subgroupOf U) = u2 := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_toFibre_inj.solution

end

end RH.FLTLaws
