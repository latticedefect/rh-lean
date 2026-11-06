-- GENERATED definitions from intake/raw/plans_2026-11-05/hammer/WidenTwoQ.lean@c7492c41 (whole file; commit c7492c41, the n = 2 rung on photon-free level-3 windows) :: RH.Plans.Hammer.WidenTwoQ.K2
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenTwoQ.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenTwoQ = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

namespace RH.Hammer.WidenTwoQ

section
open RH.Thesis MeasureTheory

noncomputable def K2 (τ : ℝ) : ℝ := archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)

end

end RH.Hammer.WidenTwoQ
