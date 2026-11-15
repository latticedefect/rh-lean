-- GENERATED definitions from intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: Lift5) :: RH.QiLift5.P5, RH.QiLift5.certCp, RH.QiLift5.certC, RH.QiLift5.certS, RH.QiLift5.certD
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean; laid out at the pin as module Plans.Nov12.Lift5 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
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

namespace RH.QiLift5

noncomputable section

/-- `P₅(τ) = (cos(τ log 5) + 3τ sin(τ log 5))/(τ² + ¼)`. -/
def P5 (τ : ℝ) : ℝ := (Real.cos (τ * Real.log 5) + 3 * τ * Real.sin (τ * Real.log 5)) / (τ ^ 2 + 1 / 4)

end

end RH.QiLift5

namespace RH.QiLift5

noncomputable section

/-- The photon coefficient in rational form: `c = c′ √5/2`. -/
def certCp : ℝ := -135981 / 1000000

end

end RH.QiLift5

namespace RH.QiLift5

noncomputable section

/-- The photon coefficient. -/
def certC : ℝ := certCp * Real.sqrt 5 / 2

end

end RH.QiLift5

namespace RH.QiLift5

noncomputable section

/-- The frequencies (all `> log 5`). -/
def certS : Fin 14 → ℝ :=
  ![829719 / 500000, 904719 / 500000, 1104719 / 500000, 1354719 / 500000, 1579719 / 500000, 1779719 / 500000,
    2279719 / 500000, 2779719 / 500000, 2979719 / 500000, 3479719 / 500000, 3704719 / 500000, 4179719 / 500000,
    4404719 / 500000, 4804719 / 500000]

end

end RH.QiLift5

namespace RH.QiLift5

noncomputable section

/-- The cosine coefficients. -/
def certD : Fin 14 → ℝ :=
  ![55422023 / 250000, -306609841 / 1000000, 11976457 / 125000, 631219 / 1000000, -6066697 / 250000,
    15535153 / 1000000, -871749 / 250000, 3616073 / 1000000, -370181 / 125000, 1347817 / 1000000, -184497 / 200000,
    39847 / 125000, -6639 / 40000, 9627 / 500000]

end

end RH.QiLift5
