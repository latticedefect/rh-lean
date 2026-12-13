-- GENERATED definitions from intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_ssPlaces_finite.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: ModularCurve_ssPlaces_finite) :: RHIntake.FLTInputs.ModularCurve_ssPlaces_finite
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_ssPlaces_finite.lean; laid out at the pin as module Plans.Nov16.FLTInputs.ModularCurve_ssPlaces_finite = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Subfield.Defs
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
import Mathlib.Data.Finite.Defs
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
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularNodePlaces

section

open ModularCurve in
/-- The statement of `ModularCurve.ssPlaces_finite` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: there are finitely many supersingular places. -/
def RHIntake.FLTInputs.ModularCurve_ssPlaces_finite : Prop :=
  ∀ (q N : ℕ) [NeZero N] (K : Type*) [Field K] [DecidableEq K]
    [Fact q.Prime] [IsAlgClosed K] [CharP K q],
  (ModularCurve.ssPlaces q N K).Finite

end
