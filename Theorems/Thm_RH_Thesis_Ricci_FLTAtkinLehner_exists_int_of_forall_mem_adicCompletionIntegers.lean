-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.exists_int_of_forall_mem_adicCompletionIntegers
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_exists_int_of_forall_mem_adicCompletionIntegers
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra
open scoped TensorProduct

open IsDedekindDomain NumberField in
/-- A rational that is integral at every finite place is an integer. -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-exists-int-of-forall-mem-adiccompletionintegers"]
theorem exists_int_of_forall_mem_adicCompletionIntegers (q : ℚ)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q) v) ∈ v.adicCompletionIntegers ℚ) :
    ∃ n : ℤ, q = n := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_exists_int_of_forall_mem_adicCompletionIntegers.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
