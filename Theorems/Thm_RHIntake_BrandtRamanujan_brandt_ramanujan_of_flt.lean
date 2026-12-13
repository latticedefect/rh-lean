-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/BrandtRamanujanFLT.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: BrandtRamanujanFLT) :: RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/BrandtRamanujanFLT.lean; laid out at the pin as module Plans.Nov16.BrandtRamanujanFLT = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_brandt_ramanujan_of_flt
import Definitions.Def_U64_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.Def_U64_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero
import Definitions.Def_U64_ModularCurve_heckeAlphaCIntegral_unconditional
import Definitions.Def_U64_ModularCurve_heckeBetaCIntegral_unconditional
import Definitions.Def_U64_ModularCurve_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_kroneckerCongruence
import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_ssPlaces_finite
import Definitions.Def_U64_ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat
import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
import Definitions.Def_U64_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RHIntake.BrandtRamanujan

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra Matrix Polynomial ModularCurve CerednikDrinfeld

open RHIntake.FLTInputs in
/-- For a maximal order `Λ` of the definite quaternion algebra over `ℚ` ramified exactly at the prime `q`, every
eigenvalue `μ ≠ ℓ + 1` of the Brandt matrix `B(ℓ)` (`ℓ ≠ q` prime) has `‖μ‖ ≤ 2√ℓ`, given eighteen statements of the FLT
tree as hypotheses (Deuring; Brandt = supersingular Hecke at level one; the toric part of `J₀(q)` at `q`; Hecke
commutativity and Eichler–Shimura on `J₀(q)`; the Weil polynomial of `X₀(q)` mod `ℓ` with its reduction; the field of
`X₀(q)`; a Frobenius over each prime; algebraically closed residue fields, algebraic over `𝔽_p`; finitely many
supersingular places; Kronecker's congruence; the two degeneracy maps integral). On the proof path: it is
`brandt_ramanujan` with its open inputs named, the `ramanujan` field of a `RH.BrandtTower` built from `Λ`. -/
@[blueprint "thm:rhintake-brandtramanujan-brandt-ramanujan-of-flt"]
theorem brandt_ramanujan_of_flt
    (hDeuring : WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (hClass : CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hES : ModularCurve_frobeniusQuadratic_JZero)
    (hSMul : ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar)
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hFrob : ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (hAlgebraic : ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat.{0})
    (hFin : ModularCurve_ssPlaces_finite.{0})
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    {a b : ℚ} (q : ℕ) [Fact q.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b q)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q)
    (v : ClassSet (Submodule.finiteIdeleStabilizer Λ) → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (hev : ((CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ)
        (primeHeckeSet Λ ℓ)).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v)
    (hne : μ ≠ ((ℓ : ℂ) + 1)) :
    ‖μ‖ ≤ 2 * Real.sqrt ℓ := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_brandt_ramanujan_of_flt.solution

end

end RHIntake.BrandtRamanujan
