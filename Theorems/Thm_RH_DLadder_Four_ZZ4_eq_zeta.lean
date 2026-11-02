-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean@bd7a14c3 (whole file except the chunks of the pasted duplicates (config spans); commit bd7a14c3, Jacobi four squares and the D = 4 rung) :: RH.Plans.DLadder.Four.ZZ4_eq_zeta
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean; laid out at the pin as module Plans.Nov02.DLadderFour = config preamble + lines 1-1587, 1618-1618, 1624-1624, 1642-1642, 1659-1659, 1688-1694, 1697-1707, 1709-1779, 1786-1833, 1837-1863, 1868-1868, 1873-1873, 1883-1883, 1886-1949, 1957-1962, 1968-2491 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_Four_ZZ4_eq_zeta
import Definitions.Def_RH_DLadderFour
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DLadder.Four

section
open Real MeasureTheory Filter Topology Asymptotics
open Complex ArithmeticFunction

/-- **`Z_{ℤ⁴}(s) = 8 (1 − 4^{1−s}) ζ(s) ζ(s − 1)` for `Re s > 2`.** The Epstein zeta function
`Z_{ℤ⁴}(s) = ∑_{v ≠ 0} |v|^{-2s}` via Jacobi's `r₄(n) = 8 ∑_{d | n, 4 ∤ d} d` (`jacobi_four_squares`). -/
@[blueprint "thm:rh-dladder-four-zz4-eq-zeta"]
theorem ZZ4_eq_zeta {s : ℂ} (hs : 2 < s.re) :
    ZZ4 s = 8 * (riemannZeta s * ((1 - (4 : ℂ) ^ (1 - s)) * riemannZeta (s - 1))) := by p2m_exact_reverting @P2MW.S_RH_DLadder_Four_ZZ4_eq_zeta.solution

end

end RH.DLadder.Four
