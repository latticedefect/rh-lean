-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: HeckeCosets) :: RH.GluedGenus.inv_natCast_not_mem_adicCompletionIntegers
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean; laid out at the pin as module Plans.Dec12.HeckeCosets = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_inv_natCast_not_mem_adicCompletionIntegers
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace RH.GluedGenus

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType

/-- For `n ≠ 0` with `n` in the prime of `v`, `n⁻¹` is not a `v`-adic integer. On the proof path it is the
non-integrality of `ℓ⁻¹` at the place over `ℓ` that separates the Hecke cosets (step 8). -/
@[blueprint "thm:rh-gluedgenus-inv-natcast-not-mem-adiccompletionintegers"]
theorem inv_natCast_not_mem_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : n ≠ 0)
    (hnv : ((n : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    ((n : v.adicCompletion ℚ))⁻¹ ∉ v.adicCompletionIntegers ℚ := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_inv_natCast_not_mem_adicCompletionIntegers.solution

end

end RH.GluedGenus
