-- GENERATED definitions from intake/raw/plans_2026-11-03/attack_curves/Rung.lean@28098772 (whole file; commit 28098772, E8 rung D=8m multiplier sign) :: RH.AttackCurves.eisMult
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rung.lean; laid out at the pin as module Plans.Nov03.Rung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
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

namespace RH.AttackCurves

section
open Complex

/-- The real value of the multiplier on the unitary line. -/
noncomputable def eisMult (m : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * 2 * ((2 * Real.pi) ^ (4 * m))⁻¹ * Real.cosh (Real.pi * t / 2)
    * ‖Gamma (2 * m + t * I)‖ ^ 2 * ‖riemannZeta (2 * m + t * I)‖ ^ 2

end

end RH.AttackCurves
