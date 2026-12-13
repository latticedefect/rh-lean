-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SSGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SSGenus) :: RH.GluedGenus.heckeAt_ssGenus_of_ne
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SSGenus.lean; laid out at the pin as module Plans.Dec12.SSGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_heckeAt_ssGenus_of_ne
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Definitions.Def_U64_GluedGenus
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
import Vendor.FLT.Definitions.Def_ModularCurve_SSDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularNodePlaces
import Vendor.FLT.Definitions.Def_ModularCurve_X0
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RH.GluedGenus

section
open ModularCurve CerednikDrinfeld RHIntake.FLTInputs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [DecidableEq K] (N : ℕ) [NeZero N]
  [Fintype ↥(ssPlaces p N K)] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
  (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
    (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
  (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1)

/-- **The gluing at `ℓ ≠ p` is the supersingular `ℓ`-correspondence.** For a prime `ℓ ≠ p`, the gluing operator of the
supersingular genus at `ℓ` is the FLT tree's matrix `ssHeckeMatrixC` of the `ℓ`-correspondence on the supersingular places,
transposed and read in `ℚ`. On the proof path it is the genus's operator at the good primes, with no Brandt matrix. -/
@[blueprint "thm:rh-gluedgenus-heckeat-ssgenus-of-ne"]
theorem heckeAt_ssGenus_of_ne (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (i j : ↥(ssPlaces p N K)) :
    heckeAt (ssGenus p K N data hKr hlegs hw) ℓ i j =
      ((ssHeckeMatrixC p K N ℓ (hlegs ℓ).1 (hlegs ℓ).2 j i : ℤ) : ℚ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_heckeAt_ssGenus_of_ne.solution

end

end RH.GluedGenus
