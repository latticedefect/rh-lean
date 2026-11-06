-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean@8d421c36 (whole file; commit 8d421c36, fibre masses: the sum over a fibre of 1/|Gamma cap U'^g| is [U:U']/|Gamma cap U^x|) :: RH.FLTLaws.toFibre_orbit
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean; laid out at the pin as module Plans.Nov06.FibreMass = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_toFibre_orbit
import Definitions.Def_RH_FibreMass
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Quotient
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- `toFibre` is constant on `Hx`-orbits. -/
@[blueprint "thm:rh-fltlaws-tofibre-orbit"]
theorem toFibre_orbit (h : Hx Γ U x) (c : U ⧸ U'.subgroupOf U) :
    toFibre Γ U' U x (h • c) = toFibre Γ U' U x c := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_toFibre_orbit.solution

end

end RH.FLTLaws
