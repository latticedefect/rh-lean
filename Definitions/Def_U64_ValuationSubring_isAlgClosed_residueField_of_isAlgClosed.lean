-- GENERATED definitions from intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: ValuationSubring_isAlgClosed_residueField_of_isAlgClosed) :: RHIntake.FLTInputs.ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.lean; laid out at the pin as module Plans.Nov16.FLTInputs.ValuationSubring_isAlgClosed_residueField_of_isAlgClosed = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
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

section

open ValuationSubring in
/-- The statement of `ValuationSubring.isAlgClosed_residueField_of_isAlgClosed` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: the residue fields are algebraically closed. -/
def RHIntake.FLTInputs.ValuationSubring_isAlgClosed_residueField_of_isAlgClosed : Prop :=
  ∀ {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L),
  IsAlgClosed (IsLocalRing.ResidueField ↥A)

end
