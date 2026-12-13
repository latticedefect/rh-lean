-- GENERATED definitions from intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull) :: RHIntake.FLTInputs.ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull.lean; laid out at the pin as module Plans.Nov16.FLTInputs.ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Order.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Order.Lattice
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
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_X0
import Vendor.FLT.Definitions.Def_ModularCurve_X1

section

open ModularCurve CongruenceSubgroup in

open ModularCurve in
/-- The statement of `ModularCurve.qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: the `q`-expansion function field of `Γ₀(M)` is the one `J₀(M)` is built on. -/
def RHIntake.FLTInputs.ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull : Prop :=
  ∀ (M : ℕ) [NeZero M],
  qExpFunctionFieldC ℚ (Gamma0 M) = modularFunctionFieldFull M

end
