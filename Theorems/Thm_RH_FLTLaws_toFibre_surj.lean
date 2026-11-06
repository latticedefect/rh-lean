-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean@8d421c36 (whole file; commit 8d421c36, fibre masses: the sum over a fibre of 1/|Gamma cap U'^g| is [U:U']/|Gamma cap U^x|) :: RH.FLTLaws.toFibre_surj
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean; laid out at the pin as module Plans.Nov06.FibreMass = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_toFibre_surj
import Definitions.Def_RH_FibreMass
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- `toFibre` reaches every level-`U'` class lying over the class of `x`. -/
@[blueprint "thm:rh-fltlaws-tofibre-surj"]
theorem toFibre_surj (g : G) (hg : DoubleCoset.mk Γ U g = DoubleCoset.mk Γ U x) :
    ∃ u : U, toFibre Γ U' U x u = DoubleCoset.mk Γ U' g := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_toFibre_surj.solution

end

end RH.FLTLaws
