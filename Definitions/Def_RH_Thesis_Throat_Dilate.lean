-- GENERATED definitions from intake/raw/plans_2026-11-01/throat/Throat.lean@ad51a8f (whole file; namespace OAI.Bridge.Throat -> RH.Thesis.Throat; the one-dimensional throat of node/unit24-xi-casimir:intake/raw/plans_2026-11-01/thesis_xi/Throat.lean, origin new-physics/openai-math/lean/OAI/Bridge/Throat.lean, plus its n-dimensional section) :: OAI.Bridge.Throat.xi, OAI.Bridge.Throat.dilate, OAI.Bridge.Throat.dilateN
-- (intake copy intake/raw/plans_2026-11-01/throat/Throat.lean; laid out at the pin as module Plans.Nov01.Throat = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit25 (Stage 2 spans; namespaces `OAI.Bridge.Throat` -> `RH.Thesis.Throat`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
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

namespace RH.Thesis.Throat

section
open Real MeasureTheory

/-- The Gaussian state `ξ(u) = 2^{1/4} e^{−πu²}`. -/
noncomputable def xi (u : ℝ) : ℝ := 2 ^ (1 / 4 : ℝ) * exp (-π * u ^ 2)

end

end RH.Thesis.Throat

namespace RH.Thesis.Throat

section
open Real MeasureTheory

/-- The dilation flow `(U_x f)(u) = e^{x/2} f(e^x u)`. -/
noncomputable def dilate (x : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ := exp (x / 2) * f (exp x * u)

end

end RH.Thesis.Throat

namespace RH.Thesis.Throat

section
open Real MeasureTheory

/-- The `n`-dimensional dilated Gaussian state `Uₓ ξₙ`, as a product over coordinates. -/
noncomputable def dilateN (n : ℕ) (x : ℝ) (u : Fin n → ℝ) : ℝ := ∏ i, dilate x xi (u i)

end

end RH.Thesis.Throat
