-- GENERATED definitions from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.bump, RH.GhostDigamma.Bq, RH.GhostDigamma.Aq, RH.GhostDigamma.NegExists
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil

/-- The smooth even bump supported in `[-1/2, 1/2]`: `u = 1` on `[-1/4, 1/4]`, `0 ≤ u ≤ 1`. -/
noncomputable def bump (w : ℝ) : ℝ :=
  Real.smoothTransition (4 * (1 / 2 - w)) * Real.smoothTransition (4 * (1 / 2 + w))

end

end RH.GhostDigamma

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil
open scoped FourierTransform

/-- Door 1's Gram entry (copied verbatim from `doors/ghost/Ghost.lean`). -/
noncomputable def Bq (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * archBilin g h - 2 * primeBilin x g h

end

end RH.GhostDigamma

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil
open scoped FourierTransform

noncomputable def Aq (x : ℝ) (g : ℝ → ℝ) : ℝ := Bq x g g

end

end RH.GhostDigamma

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil
open scoped FourierTransform

/-- A negative vector: some level-`y` window has `Aq x g < 0`. -/
def NegExists (x y : ℝ) : Prop := ∃ g : ℝ → ℝ, IsWindow y g ∧ Aq x g < 0

end

end RH.GhostDigamma
