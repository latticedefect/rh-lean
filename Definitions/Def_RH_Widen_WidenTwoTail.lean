-- GENERATED definitions from intake/raw/plans_2026-11-05/hammer/WidenTwoTail.lean@c7492c41 (whole file; commit c7492c41, K2 >= 0.02 for tau >= 24) :: RH.Plans.Hammer.WidenTwoTail.K2
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenTwoTail.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenTwoTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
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

namespace RH.Hammer.WidenTwoTail

section
open RH.Thesis

noncomputable def K2 (τ : ℝ) : ℝ := archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)

end

end RH.Hammer.WidenTwoTail
