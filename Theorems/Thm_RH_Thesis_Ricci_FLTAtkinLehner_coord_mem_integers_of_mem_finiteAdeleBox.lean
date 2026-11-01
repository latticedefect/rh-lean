-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.coord_mem_integers_of_mem_finiteAdeleBox
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_coord_mem_integers_of_mem_finiteAdeleBox
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra
open scoped TensorProduct

open IsDedekindDomain NumberField in
/-- Every `ℚ`-linear functional that is `ℤ`-valued on `Λ` is `Ẑ`-valued on the finite-adelic box of `Λ`. -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-coord-mem-integers-of-mem-finiteadelebox"]
theorem coord_mem_integers_of_mem_finiteAdeleBox {D : Type} [Ring D] [Algebra ℚ D] (Λ : Submodule ℤ D)
    (φ : D →ₗ[ℚ] ℚ) (hφ : ∀ z ∈ Λ, ∃ n : ℤ, φ z = n)
    (w : D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) (hw : w ∈ Submodule.finiteAdeleBox Λ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (TensorProduct.lid ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (φ.rTensor (FiniteAdeleRing (𝓞 ℚ) ℚ) w)) v
      ∈ v.adicCompletionIntegers ℚ := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_coord_mem_integers_of_mem_finiteAdeleBox.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
