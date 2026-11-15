-- GENERATED definitions from intake/raw/plans_2026-11-11/qi_level_four/Lift.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: Lift) :: RH.QiLift.certC, RH.QiLift.certS, RH.QiLift.certD
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/Lift.lean; laid out at the pin as module Plans.Nov11.Lift = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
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

namespace RH.QiLift

noncomputable section

/-- The photon coefficient. -/
def certC : ℝ := -1387527 / 500000

end

end RH.QiLift

namespace RH.QiLift

noncomputable section

/-- The frequencies (all `> log 4`). -/
def certS : Fin 7 → ℝ :=
  ![705647 / 500000, 893147 / 500000, 1305647 / 500000, 1793147 / 500000, 1805647 / 500000, 2255647 / 500000,
    2680647 / 500000]

end

end RH.QiLift

namespace RH.QiLift

noncomputable section

/-- The cosine coefficients. -/
def certD : Fin 7 → ℝ :=
  ![13524229 / 125000, -148232003 / 1000000, 49606041 / 1000000, -386433 / 40000, -1638867 / 1000000,
    1792009 / 500000, -837849 / 1000000]

end

end RH.QiLift
