-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean@8d421c36 (whole file; commit 8d421c36, fibre masses: the sum over a fibre of 1/|Gamma cap U'^g| is [U:U']/|Gamma cap U^x|) :: RH.FLTLaws.fibre_mass
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean; laid out at the pin as module Plans.Nov06.FibreMass = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_fibre_mass
import Definitions.Def_RH_FibreMass
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Quotient
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- **The fibre-mass formula.** Over the class of `x`, the level-`U'` classes are the `Hx`-orbits on `U / U'`
(`toFibre_orbit`, `toFibre_inj`, `toFibre_surj`), and the reciprocal stabiliser sizes `|Γ ∩ g U' g⁻¹|` (at the
representative `g = x u` of each orbit) sum to `[U : U'] / |Γ ∩ x U x⁻¹|`. -/
@[blueprint "thm:rh-fltlaws-fibre-mass"]
theorem fibre_mass (hUU : U' ≤ U) [Fintype (Hx Γ U x)] [Fintype (U ⧸ U'.subgroupOf U)]
    [Fintype (Quotient (MulAction.orbitRel (Hx Γ U x) (U ⧸ U'.subgroupOf U)))]
    [∀ c : U ⧸ U'.subgroupOf U, Fintype (MulAction.stabilizer (Hx Γ U x) c)] :
    ∑ ω : Quotient (MulAction.orbitRel (Hx Γ U x) (U ⧸ U'.subgroupOf U)),
        (1 : ℚ) / Nat.card (Γ ⊓ U'.map (MulAut.conj (x * (ω.out.out : U))).toMonoidHom : Subgroup G)
      = Nat.card (U ⧸ U'.subgroupOf U) / Nat.card (Hx Γ U x) := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_fibre_mass.solution

end

end RH.FLTLaws
