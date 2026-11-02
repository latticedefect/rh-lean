-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadderLow.lean@c1198115 (whole file except the chunks of the pasted duplicates (config spans); commit c1198115, the D = 2 rung) :: RH.Plans.DLadder.Low.ZZ2_eq_zeta
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderLow.lean; laid out at the pin as module Plans.Nov02.DLadderLow = config preamble + lines 1-618, 649-649, 655-655, 673-673, 690-690, 719-725, 728-738, 740-864, 868-894, 899-899, 904-904, 914-914, 917-967, 975-975, 978-978, 984-1405 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_Low_ZZ2_eq_zeta
import Definitions.Def_RH_DLadderLow
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DLadder.Low

section
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **`Z_{ℤ²}(s) = 4 · ζ(s) · L(χ₋₄, s)` for `Re s > 1`.** The Epstein zeta function
`Z_{ℤ²}(s) = ∑_{(a,b) ≠ 0} (a² + b²)^{-s}` via `r₂(n) = 4 ∑_{d | n} χ₋₄(d)` (`r_eq`). -/
@[blueprint "thm:rh-dladder-low-zz2-eq-zeta"]
theorem ZZ2_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    ZZ2 s = 4 * (riemannZeta s * DirichletCharacter.LFunction chiC s) := by p2m_exact_reverting @P2MW.S_RH_DLadder_Low_ZZ2_eq_zeta.solution

end

end RH.DLadder.Low
