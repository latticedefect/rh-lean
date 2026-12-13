-- GENERATED statement from intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean@221d40752 (lines 1-724, 726-869; commit 221d40752, plans 2026-11-07/weil positivity: HeckeMatch) :: HeckeMatch.mem_of_coprime_smul_mem
-- (intake copy intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean; laid out at the pin as module Plans.Nov07.HeckeMatch = config preamble + lines 1-724, 726-869 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_HeckeMatch_mem_of_coprime_smul_mem
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve
open P2MW.S_CerednikDrinfeld_forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet.Ws3.StepDictBody (mul_mem_finiteAdeleBox mem_ofFiniteIdele_iff' mem_finiteAdeleBox_of_mem_finiteIdeleStabilizer)

@[blueprint "thm:heckematch-mem-of-coprime-smul-mem"]
theorem mem_of_coprime_smul_mem {A : Type*} [AddCommGroup A] [Module ℚ A] (B : AddSubgroup A) {ℓ N : ℕ}
    (hcop : Nat.Coprime ℓ N) {y : A} (h1 : (ℓ : ℚ) • y ∈ B) (h2 : (N : ℚ) • y ∈ B) : y ∈ B := by p2m_exact_reverting @P2MW.S_HeckeMatch_mem_of_coprime_smul_mem.solution

end

end HeckeMatch
