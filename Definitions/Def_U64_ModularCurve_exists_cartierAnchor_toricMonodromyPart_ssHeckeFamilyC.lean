-- GENERATED definitions from intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC) :: RHIntake.FLTInputs.ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC.lean; laid out at the pin as module Plans.Nov16.FLTInputs.ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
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
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_FLTPrelim_Ramification
import Vendor.FLT.Definitions.Def_HeckeGalois_EichlerShimura
import Vendor.FLT.Definitions.Def_ModularCurve_ArithmeticGalois
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_ComponentGroup
import Vendor.FLT.Definitions.Def_ModularCurve_ComponentGroupHecke
import Vendor.FLT.Definitions.Def_ModularCurve_HeckeModule
import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
import Vendor.FLT.Definitions.Def_ModularCurve_KroneckerTransport
import Vendor.FLT.Definitions.Def_ModularCurve_SSDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularNodePlaces
import Vendor.FLT.Definitions.Def_ModularCurve_ToricMonodromyPart
import Vendor.FLT.Definitions.Def_ModularCurve_X0
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

section
open ModularCurve

open ModularCurve in
/-- The statement of `ModularCurve.exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: the toric part of `J₀(q)` at `q` is `Hom(X, κ̄ˣ)` with `T_ℓ` acting by the supersingular Hecke matrix. -/
def RHIntake.FLTInputs.ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L Lp : ℕ) [NeZero L] [NeZero Lp] (hL : Lp = L * p) (hpL : ¬ p ∣ L)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField ↥A)] [CharP (IsLocalRing.ResidueField ↥A) p]
    [Fintype ↥(ssPlaces p L (IsLocalRing.ResidueField ↥A))]
    [DecidableEq ↥(ssPlaces p L (IsLocalRing.ResidueField ↥A))]
    (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField ↥A) L ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField ↥A) L ℓ).toRingHom.IsIntegral),
  letI := heckeModuleBar Lp
    ∃ (n : Nat.Primes → ℤ)
      (hcol : ∀ ℓ : Nat.Primes,
        HeckeRowSums (ssHeckeFamilyC p (IsLocalRing.ResidueField ↥A) L data hKr hlegs ℓ).transpose (n ℓ))
      (ε : ↥(toricMonodromyPart (J := JZero Lp) p (A.inertiaSubgroupIn ℚ)) ≃+
          (↥(characterLattice ↥(ssPlaces p L (IsLocalRing.ResidueField ↥A))) →+ Additive (IsLocalRing.ResidueField ↥A)ˣ)),
      (∀ (ℓ : Nat.Primes) (y : ↥(toricMonodromyPart (J := JZero Lp) p (A.inertiaSubgroupIn ℚ)))
        (x : ↥(characterLattice ↥(ssPlaces p L (IsLocalRing.ResidueField ↥A)))),
        ε (heckeGen ℓ • y) x =
          ε y (heckeCharacterAction (ssHeckeFamilyC p (IsLocalRing.ResidueField ↥A) L data hKr hlegs ℓ).transpose
            (hcol ℓ) x)) ∧
      (∀ ℓ : Nat.Primes, ¬ (ℓ : ℕ) ∣ Lp → n ℓ = ((ℓ : ℕ) : ℤ) + 1)

end
