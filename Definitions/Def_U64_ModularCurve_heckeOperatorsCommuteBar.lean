-- GENERATED definitions from intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_heckeOperatorsCommuteBar.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: ModularCurve_heckeOperatorsCommuteBar) :: RHIntake.FLTInputs.ModularCurve_heckeOperatorsCommuteBar
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_heckeOperatorsCommuteBar.lean; laid out at the pin as module Plans.Nov16.FLTInputs.ModularCurve_heckeOperatorsCommuteBar = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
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
import Vendor.FLT.Definitions.Def_ModularCurve_HeckeModule

section

open ModularCurve in
/-- The statement of `ModularCurve.heckeOperatorsCommuteBar` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: the Hecke operators on `J₀(N)` commute, so `heckeGen ℓ` acts on `J₀(N)` as `T_ℓ`. -/
def RHIntake.FLTInputs.ModularCurve_heckeOperatorsCommuteBar : Prop :=
  ∀ (N : ℕ) [NeZero N],
  ModularCurve.HeckeOperatorsCommuteBar N

end
