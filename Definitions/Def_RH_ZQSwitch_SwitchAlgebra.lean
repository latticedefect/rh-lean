-- GENERATED definitions from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.hypB, RH.ZQSwitch.twoB, RH.ZQSwitch.Step
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Defs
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

namespace RH.ZQSwitch

section

/-- The hyperbolic form on `K × K`: `hypB u v = u.1 * v.2 + u.2 * v.1`. -/
def hypB {K : Type*} [Field K] (u v : K × K) : K := u.1 * v.2 + u.2 * v.1

end

end RH.ZQSwitch

namespace RH.ZQSwitch

section

/-- The orthogonal sum of two hyperbolic planes `H₊ ⊕ H₋`: `twoB x y = hypB x.1 y.1 + hypB x.2 y.2`. -/
def twoB {K : Type*} [Field K] (x y : (K × K) × (K × K)) : K :=
  hypB x.1 y.1 + hypB x.2 y.2

end

end RH.ZQSwitch

namespace RH.ZQSwitch

section

/-- The sign-count steps on `(p, m)` = (number of + signs, number of − signs): the one-sign moves `(p, 0) → (p - 1, 1)` for `p ≥ 2` and `(0, m) → (1, m - 1)` for `m ≥ 2`, and the mixed switch `(p, m) → (p - 1, m - 1)` for `p, m ≥ 1` with `p + m ≥ 3`. -/
inductive Step : ℕ × ℕ → ℕ × ℕ → Prop
  | pos (p : ℕ) (hp : 2 ≤ p) : Step (p, 0) (p - 1, 1)
  | neg (m : ℕ) (hm : 2 ≤ m) : Step (0, m) (1, m - 1)
  | mixed (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (h3 : 3 ≤ p + m) : Step (p, m) (p - 1, m - 1)

end

end RH.ZQSwitch
