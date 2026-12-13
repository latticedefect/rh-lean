-- GENERATED definitions from intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_heckeAlphaCIntegral_unconditional.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: ModularCurve_heckeAlphaCIntegral_unconditional) :: RHIntake.FLTInputs.ModularCurve_heckeAlphaCIntegral_unconditional
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ModularCurve_heckeAlphaCIntegral_unconditional.lean; laid out at the pin as module Plans.Nov16.FLTInputs.ModularCurve_heckeAlphaCIntegral_unconditional = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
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
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

section

open ModularCurve in
/-- The statement of `ModularCurve.heckeAlphaCIntegral_unconditional` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: the first degeneracy map is integral, an input to the supersingular Hecke matrix. -/
def RHIntake.FLTInputs.ModularCurve_heckeAlphaCIntegral_unconditional : Prop :=
  ∀ (k : Type*) [Field k] (N q : ℕ) [NeZero N] [NeZero q],
  HeckeAlphaCIntegral k N q

end
