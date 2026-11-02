-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean@bd7a14c3 (whole file except the chunks of the pasted duplicates (config spans); commit bd7a14c3, Jacobi four squares and the D = 4 rung) :: RH.Plans.DLadder.Four.mellin_P4reg_eq_zero_iff_zeta
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean; laid out at the pin as module Plans.Nov02.DLadderFour = config preamble + lines 1-1587, 1618-1618, 1624-1624, 1642-1642, 1659-1659, 1688-1694, 1697-1707, 1709-1779, 1786-1833, 1837-1863, 1868-1868, 1873-1873, 1883-1883, 1886-1949, 1957-1962, 1968-2491 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_Four_mellin_P4reg_eq_zero_iff_zeta
import Definitions.Def_RH_DLadderFour
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DLadder.Four

section
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **`D = 4` absorption statement.** In the strip `0 < Re s < 4`, `s ≠ 2`, the regularised Mellin spectrum of the
`ℤ⁴` absorption state `P₄(u) − u^{-4}` vanishes exactly when `ζ(s/2) = 0`, or `ζ(s/2 − 1) = 0`, or `4^{1−s/2} = 1`
(the last family lies on `Re s = 2`). With `w = s/2` the first two are the lines `Re w = 1/2` and `Re w = 3/2`
(nontrivial zeros of `ζ(w)`, resp. of `ζ(w − 1)`) under RH. -/
@[blueprint "thm:rh-dladder-four-mellin-p4reg-eq-zero-iff-zeta"]
theorem mellin_P4reg_eq_zero_iff_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 4) (h2 : s ≠ 2) :
    mellin (fun u => ((P4reg u : ℝ) : ℂ)) s = 0 ↔
      riemannZeta (s / 2) = 0 ∨ riemannZeta (s / 2 - 1) = 0 ∨ (4 : ℂ) ^ (1 - s / 2) = 1 := by p2m_exact_reverting @P2MW.S_RH_DLadder_Four_mellin_P4reg_eq_zero_iff_zeta.solution

end

end RH.DLadder.Four
