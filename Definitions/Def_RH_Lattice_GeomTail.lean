-- GENERATED definitions from intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean@fb0b6719 (whole file; commit fb0b6719, geometric ratio tail bounds (Apache-2.0 header kept)) :: RH.Thesis.PackingMine.powGeomTerm, RH.Thesis.PackingMine.powGeomRatio
-- (intake copy intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean; laid out at the pin as module Plans.Nov01.GeomTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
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

namespace RH.Thesis.PackingMine

noncomputable section
open scoped BigOperators Real

/-- The basic term `(n+1)^k * q^n` that appears when bounding coefficients by polynomials in `n`. -/
def powGeomTerm (q : ℝ) (k : ℕ) (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ k) * q ^ n

end

end RH.Thesis.PackingMine

namespace RH.Thesis.PackingMine

noncomputable section
open scoped BigOperators Real

/-- A uniform bound on successive ratios of `powGeomTerm` starting at `N`. -/
def powGeomRatio (q : ℝ) (k N : ℕ) : ℝ :=
  q * (((N + 2 : ℝ) / (N + 1 : ℝ)) ^ k)

end

end RH.Thesis.PackingMine
