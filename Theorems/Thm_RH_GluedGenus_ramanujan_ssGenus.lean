-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SSGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SSGenus) :: RH.GluedGenus.ramanujan_ssGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SSGenus.lean; laid out at the pin as module Plans.Dec12.SSGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_ramanujan_ssGenus
import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_LatticeClasses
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
import Definitions.Def_U64_SSGenus
import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Logic.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Lattice
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_FLTPrelim_Ramification
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
import Vendor.FLT.Definitions.Def_ModularCurve_KroneckerTransport
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularNodePlaces
import Vendor.FLT.Definitions.Def_ModularCurve_X0
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RH.GluedGenus

section
open ModularCurve CerednikDrinfeld RHIntake.FLTInputs

/-- **Ramanujan on the supersingular genus, at every prime level.** For a prime `p`, a valuation ring `A` of `ℚ̄` over `p`
(residue field `κ`), and a prime `ℓ ≠ p`: the gluing of `ssGenus` over `κ` at level one at `ℓ` is a half-step family
(count `nbr ℓ`, mass `1/width`, `q = ℓ`) satisfying `HalfStepFamily.Ramanujan`, given the FLT tree's statements that
`RH.FLTRamanujan.Levels.ramanujan_every_level` takes as hypotheses. On the proof path it is the Ramanujan bound for the
general genus whose gluing at `p` is the shtuka, at every `p` and `ℓ`. -/
@[blueprint "thm:rh-gluedgenus-ramanujan-ssgenus"]
theorem ramanujan_ssGenus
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
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ) [Fact p.Prime] (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [CharP (IsLocalRing.ResidueField A) p]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar p 1 x.1)
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : YangMills.HalfStepFamily (ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
      F.q = ℓ ∧ (∀ i j, F.count i j = (ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧
      (∀ i, F.mass i = 1 / ((ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).aut i : ℝ)) ∧
      F.Ramanujan := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_ramanujan_ssGenus.solution

end

end RH.GluedGenus
