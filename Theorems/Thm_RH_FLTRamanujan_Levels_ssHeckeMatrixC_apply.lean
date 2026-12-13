-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean@ef42afd33 (whole file; commit ef42afd33, plans 2026-11-19/flt ramanujan: FLTRamanujanLevels) :: RH.FLTRamanujan.Levels.ssHeckeMatrixC_apply
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean; laid out at the pin as module Plans.Nov19.FLTRamanujanLevels = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_Levels_ssHeckeMatrixC_apply
import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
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
import Vendor.FLT.Definitions.Def_AlgebraicCurve_Correspondence
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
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
/-- The supersingular Hecke matrix at level `N` is the `β^*α_*` correspondence on points: entry `(y, x)` is the
coefficient of `y` in the correspondence `(heckeBetaC, heckeAlphaC)` applied to `[x]`, given FLT's correspondence on a
point. On the proof path: it lets FLT's width statements, stated for correspondences, act on the matrix of the toric
part. -/
@[blueprint "thm:rh-fltramanujan-levels-ssheckematrixc-apply"]
theorem ssHeckeMatrixC_apply (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (p : ℕ) {K : Type} [Field K] [DecidableEq K] (N ℓ : ℕ) [NeZero N] [NeZero ℓ]
    [AlgebraicCurve.HasPrincipalDivisors K ↥(charLDegeneracyRoof K N ℓ)]
    (hα : (heckeAlphaC K N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC K N ℓ).toRingHom.IsIntegral)
    (y x : ↥(ssPlaces p N K)) :
    ssHeckeMatrixC p K N ℓ hα hβ y x =
      AlgebraicCurve.Divisor.correspondence (heckeBetaC K N ℓ) (heckeAlphaC K N ℓ) hβ hα
        (Finsupp.single x.1 1) y.1 := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_Levels_ssHeckeMatrixC_apply.solution

end

end RH.FLTRamanujan.Levels
