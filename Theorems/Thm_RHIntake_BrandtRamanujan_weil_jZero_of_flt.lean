-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/BrandtRamanujanFLT.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: BrandtRamanujanFLT) :: RHIntake.BrandtRamanujan.weil_jZero_of_flt
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/BrandtRamanujanFLT.lean; laid out at the pin as module Plans.Nov16.BrandtRamanujanFLT = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_weil_jZero_of_flt
import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Lattice
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_EllipticCurve_FrobeniusTrace
import Vendor.FLT.Definitions.Def_FLTPrelim_Ramification
import Vendor.FLT.Definitions.Def_ModularCurve_ArithmeticGalois
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_X0
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RHIntake.BrandtRamanujan

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra Matrix Polynomial ModularCurve CerednikDrinfeld

open RHIntake.FLTInputs in
/-- The Weil polynomial of `X₀(q)` mod `ℓ` on `J₀(q)`: from the FLT statements of Weil for the modular curve mod `ℓ`, the
reduction of `J_H(q, ⊤)` mod `ℓ` (Frobenius-compatible, injective on prime-to-`ℓ` torsion, with its inputs) and the field
of `X₀(q)`, there is `P ∈ ℤ[X]` whose complex roots have norm `√ℓ` and with `P(σ) = 0` on the `r^m`-torsion of `J₀(q)`,
`σ` a Frobenius at `ℓ`, `r ≠ ℓ` prime. On the proof path: the `hW` input of `ramanujan_of_toric`. -/
@[blueprint "thm:rhintake-brandtramanujan-weil-jzero-of-flt"]
theorem weil_jZero_of_flt
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (q : ℕ) [NeZero q] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ¬ ℓ ∣ q) {r : ℕ} (hr : r.Prime) (hrℓ : r ≠ ℓ)
    (A' : ValuationSubring (AlgebraicClosure ℚ)) (hA' : A'.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A'.IsFrobeniusAt σ ℓ) :
    ∃ P : ℤ[X], (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ) ∧
      ∀ (m : ℕ) (z : JZero q), (r ^ m) • z = 0 →
        aeval (DistribSMul.toAddMonoidHom (JZero q) σ).toIntLinearMap P z = 0 := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_weil_jZero_of_flt.solution

end

end RHIntake.BrandtRamanujan
