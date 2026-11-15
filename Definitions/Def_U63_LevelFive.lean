-- GENERATED definitions from intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: LevelFive) :: RH.QiLevelFive.QK5, RH.QiLevelFive.KQ5, RH.QiLevelFive.MagicKW5.casesOn, RH.QiLevelFive.MagicKW5.noConfusion, RH.QiLevelFive.MagicKW5.rec, RH.QiLevelFive.MagicKW5, RH.QiLevelFive.MagicKW5.mk, RH.QiLevelFive.MagicKW5.mk.noConfusion
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean; laid out at the pin as module Plans.Nov12.LevelFive = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U63_LevelFour
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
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

namespace RH.QiLevelFive

noncomputable section
open RH.Thesis MeasureTheory RH.QiLevelFour
open scoped ArithmeticFunction

/-- The level-5 expression of the `ℚ(i)` form: level 4's `QK g` minus `log 2 · A_g(log 4)`. -/
def QK5 (g : ℝ → ℝ) : ℝ := QK g - Real.log 2 * autocorr g (Real.log 4)

end

end RH.QiLevelFive

namespace RH.QiLevelFive

noncomputable section
open RH.Thesis MeasureTheory RH.QiLevelFour
open scoped ArithmeticFunction

/-- The level-5 `ℚ(i)` kernel: `K₅(τ) = k(τ) + k_χ(τ) − √2 log 2 cos(τ log 2) − log 2 cos(τ log 4)`. -/
def KQ5 (τ : ℝ) : ℝ := KQ τ - Real.log 2 * Real.cos (τ * Real.log 4)

end

end RH.QiLevelFive

namespace RH.QiLevelFive

noncomputable section
open RH.Thesis MeasureTheory RH.QiLevelFour
open scoped ArithmeticFunction

/-- **A weighted dual certificate at level 5**: frequencies beyond `log 5`, the photon kernel `Π_{log 5}`, and the weight
`(τ² + ¼)²` of the pole-free preimage, as level 4's `MagicKW` with `K₅` in place of `K`. -/
structure MagicKW5 where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  far : ∀ j, Real.log 5 < s j
  c : ℝ
  lift : ∀ τ, 0 < τ →
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + c * RH.Hammer.WeilCohnElkies.photonK (Real.log 5) τ)
      + ∑ j, d j * Real.cos (τ * s j)

end

end RH.QiLevelFive
