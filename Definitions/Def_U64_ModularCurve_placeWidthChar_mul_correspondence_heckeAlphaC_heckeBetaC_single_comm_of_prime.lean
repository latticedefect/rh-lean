-- GENERATED definitions from intake/raw/plans_2026-11-19/flt_ramanujan/FLTWidthInputs/ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.lean@87d2d1783 (whole file; commit 87d2d1783, plans 2026-11-19/flt ramanujan: ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime) :: RHIntake.FLTInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTWidthInputs/ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.lean; laid out at the pin as module Plans.Nov19.FLTWidthInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Logic.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Vendor.FLT.Definitions.Def_AlgebraicCurve_Correspondence
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

section
open AlgebraicCurve ModularCurve

open ModularCurve in
/-- The statement of `ModularCurve.placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: the width-weighted symmetry of the `ℓ`-correspondence, half of the balance of the supersingular Hecke family. -/
def RHIntake.FLTInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime : Prop :=
  ∀ (M s q' : ℕ) [NeZero M] [NeZero s] (hs : s.Prime) [Fact q'.Prime]
    (hsq' : s ≠ q') (hq'M : ¬ q' ∣ M) (hsM : ¬ s ∣ M)
    {k : Type*} [Field k] [CharP k q'] [IsAlgClosed k] [DecidableEq k]
    [HasPrincipalDivisors k ↥(charLDegeneracyRoof k M s)]
    (hα : HeckeAlphaCIntegral k M s) (hβ : HeckeBetaCIntegral k M s)
    (v t : Place k ↥(modularFunctionFieldC k M)),
  (placeWidthChar q' M v : ℤ)
        * Divisor.correspondence (heckeAlphaC k M s) (heckeBetaC k M s) hα hβ (Finsupp.single t 1) v
      = (placeWidthChar q' M t : ℤ)
        * Divisor.correspondence (heckeAlphaC k M s) (heckeBetaC k M s) hα hβ (Finsupp.single v 1) t

end
