-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean@8d421c36 (whole file; commit 8d421c36, fibre masses: the sum over a fibre of 1/|Gamma cap U'^g| is [U:U']/|Gamma cap U^x|) :: RH.FLTLaws.mem_stab_iff
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean; laid out at the pin as module Plans.Nov06.FibreMass = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_mem_stab_iff
import Definitions.Def_RH_FibreMass
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Quotient
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Coset.Defs

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- **The stabiliser of `[u]` is `Γ ∩ (x u) U' (x u)⁻¹`.** -/
@[blueprint "thm:rh-fltlaws-mem-stab-iff"]
theorem mem_stab_iff (u : U) (g : Hx Γ U x) :
    g • (u : U ⧸ U'.subgroupOf U) = u ↔ (g : G) ∈ U'.map (MulAut.conj (x * u)).toMonoidHom := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_mem_stab_iff.solution

end

end RH.FLTLaws
