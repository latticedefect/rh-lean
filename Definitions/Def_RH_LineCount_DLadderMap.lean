-- GENERATED definitions from intake/raw/plans_2026-11-05/hammer/DLadderMap.lean@a3f53b2a (whole file; commit a3f53b2a, the D-ladder relabelling identities) :: RH.Plans.Hammer.DLadderMap.copy1, RH.Plans.Hammer.DLadderMap.copy2
-- (intake copy intake/raw/plans_2026-11-05/hammer/DLadderMap.lean; laid out at the pin as module Plans.Nov05.DLadderMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Mathlib.Data.Complex.Basic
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

namespace RH.DLadderMap

section

/-- The two copies of `ρ` at rung `D`. -/
def copy1 (ρ : ℂ) : ℂ := 2 * ρ

end

end RH.DLadderMap

namespace RH.DLadderMap

section

def copy2 (D : ℝ) (ρ : ℂ) : ℂ := 2 * ρ + (D - 2)

end

end RH.DLadderMap
