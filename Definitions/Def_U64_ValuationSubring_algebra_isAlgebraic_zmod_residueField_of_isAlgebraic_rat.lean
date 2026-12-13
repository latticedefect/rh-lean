-- GENERATED definitions from intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat) :: RHIntake.FLTInputs.ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat.lean; laid out at the pin as module Plans.Nov16.FLTInputs.ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic
import Mathlib.RingTheory.Algebraic.Defs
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
/-- The statement of `ValuationSubring.algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: the residue fields are algebraic over `𝔽_p`. -/
def RHIntake.FLTInputs.ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat : Prop :=
  ∀ (K : Type*) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (A : ValuationSubring K) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (IsLocalRing.ResidueField ↥A)],
  Algebra.IsAlgebraic (ZMod p) (IsLocalRing.ResidueField ↥A)

end
