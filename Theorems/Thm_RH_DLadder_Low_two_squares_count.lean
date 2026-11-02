-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadderLow.lean@c1198115 (whole file except the chunks of the pasted duplicates (config spans); commit c1198115, the D = 2 rung) :: RH.Plans.DLadder.Low.two_squares_count
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderLow.lean; laid out at the pin as module Plans.Nov02.DLadderLow = config preamble + lines 1-618, 649-649, 655-655, 673-673, 690-690, 719-725, 728-738, 740-864, 868-894, 899-899, 904-904, 914-914, 917-967, 975-975, 978-978, 984-1405 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_Low_two_squares_count
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Defs.Filter

namespace RH.DLadder.Low

section
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **Two-square theorem, in lattice-point form.** For `n ≥ 1`,
`#{(a, b) ∈ ℤ² : a² + b² = n} = 4 ∑_{d | n} χ₋₄(d)`, `χ₋₄ = ZMod.χ₄` the nontrivial character mod 4. -/
@[blueprint "thm:rh-dladder-low-two-squares-count"]
theorem two_squares_count (n : ℕ) (hn : 0 < n) :
    (Nat.card {v : ℤ × ℤ // v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)} : ℤ) =
      4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by p2m_exact_reverting @P2MW.S_RH_DLadder_Low_two_squares_count.solution

end

end RH.DLadder.Low
