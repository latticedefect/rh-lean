-- GENERATED definitions from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.Reduced, Thermo47.instDecidableReduced, Thermo47.box, Thermo47.redForms
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.SProd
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
open Real

/-- Gauss-reduced: `|b| ≤ a ≤ c`, and `b ≥ 0` on the boundary. -/
def Reduced (a b c : ℤ) : Prop := 0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧ ((b = a ∨ b = -a ∨ a = c) → 0 ≤ b)

end

end Thermo47

namespace Thermo47

section
open Real

instance (a b c : ℤ) : Decidable (Reduced a b c) := by unfold Reduced; infer_instance

end

end Thermo47

namespace Thermo47

section
open Real

/-- The search box `0 ≤ a ≤ N`, `-N ≤ b ≤ N`, `0 ≤ c ≤ N` (built from `range` so that it computes). -/
def box (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (2 * N + 1)) ×ˢ (Finset.range (N + 1))).image
    (fun x => ((x.1 : ℤ), (x.2.1 : ℤ) - N, (x.2.2 : ℤ)))

end

end Thermo47

namespace Thermo47

section
open Real

/-- The primitive reduced forms of discriminant `D`, searched in the box of size `|D|` (contains all of them for `D < 0`). -/
def redForms (D : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (box D.natAbs).filter
    (fun x => x.2.1 ^ 2 - 4 * x.1 * x.2.2 = D ∧ Int.gcd x.1 (Int.gcd x.2.1 x.2.2) = 1 ∧ Reduced x.1 x.2.1 x.2.2)

end

end Thermo47
