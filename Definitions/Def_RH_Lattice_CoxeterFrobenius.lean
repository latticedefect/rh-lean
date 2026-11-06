-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean@3fa75e06 (whole file; commit 3fa75e06, recomputed E197 traces) :: RH.Connect.CoxeterFrobenius.numPoints, RH.Connect.CoxeterFrobenius.aP, RH.Connect.CoxeterFrobenius.coxeterPrimes, RH.Connect.CoxeterFrobenius.aE197
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean; laid out at the pin as module Plans.Nov01.CoxeterFrobenius = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.ZMod.Defs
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

namespace RH.Connect.CoxeterFrobenius

section

/-- `#E₁₉₇(𝔽_p)`, projective count: affine points of `y² + y = x³ − 5x + 4` plus the point at infinity. -/
def numPoints (p : ℕ) [NeZero p] : ℕ :=
  1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - 5 * xy.1 + 4)).card

end

end RH.Connect.CoxeterFrobenius

namespace RH.Connect.CoxeterFrobenius

section

def aP (p : ℕ) [NeZero p] : ℤ := (p : ℤ) + 1 - numPoints p

end

end RH.Connect.CoxeterFrobenius

namespace RH.Connect.CoxeterFrobenius

section

def coxeterPrimes : List ℤ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

end

end RH.Connect.CoxeterFrobenius

namespace RH.Connect.CoxeterFrobenius

section

def aE197 : List ℤ := [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7]

end

end RH.Connect.CoxeterFrobenius
