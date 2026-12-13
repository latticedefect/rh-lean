-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SSGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SSGenus) :: RH.GluedGenus.balancedAt_ssGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SSGenus.lean; laid out at the pin as module Plans.Dec12.SSGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_balancedAt_ssGenus
import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
import Definitions.Def_U64_SSGenus
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Subfield.Defs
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
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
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
import Mathlib.RingTheory.MvPowerSeries.Basic
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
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

/-- **Reciprocity of the supersingular genus at level one.** For a prime `ℓ ≠ p`, over an algebraically closed `K`, the
gluing of `ssGenus` at `ℓ` is balanced for the widths, given the FLT tree's correspondence on a point (`hCorr`) and its
two width statements (`hWcomm`, `hWexch`), through `RH.FLTRamanujan.Levels.ssHeckeMatrixC_balance`. On the proof path it is
the genus's `BalancedAt` at the good primes, which `toHalfStepFamily` needs. -/
@[blueprint "thm:rh-gluedgenus-balancedat-ssgenus"]
theorem balancedAt_ssGenus (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [IsAlgClosed K] [DecidableEq K]
    [Fintype ↥(ssPlaces p 1 K)] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces p 1 K), 0 < placeWidthChar p 1 x.1)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    [AlgebraicCurve.HasPrincipalDivisors K ↥(charLDegeneracyRoof K 1 ℓ)] :
    BalancedAt (ssGenus p K 1 data hKr hlegs hw) ℓ := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_balancedAt_ssGenus.solution

end

end RH.GluedGenus
