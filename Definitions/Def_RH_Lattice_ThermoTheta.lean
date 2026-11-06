-- GENERATED definitions from intake/raw/plans_2026-10-31/thermo_47/Theta.lean@029fda21 (whole file; commit 029fda21, finite theta-shell checks) :: Thermo47.sig
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Theta.lean; laid out at the pin as module Plans.Oct31.ThermoTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.NumberTheory.Divisors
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

namespace Thermo47

section

def sig (k n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d ^ k

end

end Thermo47
