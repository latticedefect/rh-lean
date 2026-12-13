-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean@ef42afd33 (whole file; commit ef42afd33, plans 2026-11-19/flt ramanujan: FLTRamanujanLevels) :: RH.FLTRamanujan.Levels.flt_site_sq_le_four
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean; laid out at the pin as module Plans.Nov19.FLTRamanujanLevels = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_Levels_flt_site_sq_le_four
import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.Def_U64_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero
import Definitions.Def_U64_ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof
import Definitions.Def_U64_ModularCurve_heckeAlphaCIntegral_unconditional
import Definitions.Def_U64_ModularCurve_heckeBetaCIntegral_unconditional
import Definitions.Def_U64_ModularCurve_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_kroneckerCongruence
import Definitions.Def_U64_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Lattice
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_FLTPrelim_Ramification
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
import Vendor.FLT.Definitions.Def_ModularCurve_SSDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularNodePlaces
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RH.FLTRamanujan.Levels

section
open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix

open RHIntake.FLTInputs in
/-- **The site bound at an odd prime level, from the FLT tree.** For an odd prime `p`, a valuation ring `A` over it, and
an eigenvector `v ≠ 0` (mass-zero for the place widths) of the transposed supersingular Hecke matrix `B(2)` with
eigenvalue `λ`: `(λ/√2)² ≤ 4`, given the twenty FLT statements of `ramanujan_every_level` as hypotheses. On the proof
path: the site hypothesis `c² ≤ 4` of the Lee–Yang site-product doors, at every odd prime level. -/
@[blueprint "thm:rh-fltramanujan-levels-flt-site-sq-le-four"]
theorem flt_site_sq_le_four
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
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 (hα _ 1 2) (hβ _ 1 2) b a : ℝ) * v b =
      lam * v a)
    (hperp : ∑ a, v a / (placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0) :
    (lam / Real.sqrt 2) ^ 2 ≤ 4 := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_Levels_flt_site_sq_le_four.solution

end

end RH.FLTRamanujan.Levels
