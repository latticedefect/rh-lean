-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: FrobBridge) :: RH.GluedGenus.toAbsRing, RH.GluedGenus.toAbs, RH.GluedGenus.val_le_one_of_isIntegral, RH.GluedGenus.zbarToA, RH.GluedGenus.zΩ, RH.GluedGenus.primeBelow
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean; laid out at the pin as module Plans.Dec12.FrobBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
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
import Lib.ClassField.Places.GaloisDefs

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

/-- The ring automorphism underlying an element of their `Gal(Ω/ℚ)`, on `AlgebraicClosure ℚ`. -/
noncomputable def toAbsRing (σ : Ω ≃ₐ[ℚ] Ω) : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ := σ.toRingEquiv

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

/-- An element of their `Gal(Ω/ℚ)` as an element of Mathlib's absolute Galois group of `ℚ`: the same ring automorphism
of the same field (every ring automorphism fixes `ℚ`). -/
noncomputable def toAbs (σ : Ω ≃ₐ[ℚ] Ω) : Field.absoluteGaloisGroup ℚ :=
  AlgEquiv.ofRingEquiv (f := toAbsRing σ) fun q =>
    DFunLike.congr_fun (RingHom.ext_rat ((toAbsRing σ).toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
      (algebraMap ℚ (AlgebraicClosure ℚ))) q

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

omit [Algebra ℚ Ω] in
/-- Algebraic integers have value at most 1 at every place of `Ω`. -/
theorem val_le_one_of_isIntegral (A : ValuationSubring Ω) {x : Ω} (hx : IsIntegral ℤ x) : A.valuation x ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := A))
  rw [← hy]
  exact y.2

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

/-- The algebraic integers inside a place `A` of `Ω`. -/
noncomputable def zbarToA (A : ValuationSubring Ω) : Zbar →+* A where
  toFun z := ⟨(z : AlgebraicClosure ℚ), (ValuationSubring.valuation_le_one_iff A _).1
    (val_le_one_of_isIntegral A ((mem_integralClosure_iff ℤ _).1 z.2))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

/-- An algebraic integer as an element of `Ω`. -/
def zΩ (z : Zbar) : Ω := (z : AlgebraicClosure ℚ)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

/-- The prime of the algebraic integers below a place `A` of `Ω`: the integers of value `< 1`. -/
noncomputable def primeBelow (A : ValuationSubring Ω) : Ideal Zbar :=
  (IsLocalRing.maximalIdeal A).comap (zbarToA A)

end

end RH.GluedGenus
