-- GENERATED statement from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime) :: RH.Plans.Companion.companionUnitary_imp_ramanujan
-- (intake copy intake/raw/plans_2026-11-03/companion/Companion.lean; laid out at the pin as module Plans.Nov03.Companion = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Companion_companionUnitary_imp_ramanujan
import Definitions.Def_RH_Triangle_Companion
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- CompanionUnitary implies: for prime p, y > 1 and a window v with window Hecke translate and zero pole moment, weilForm y (heckeW p v) ≤ 4 p · weilForm y v. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — companion unitarity implies the Ramanujan-type bound W_y(T_p v) ≤ 4p W_y(v) on photon-free windows, the bound taken as input by the widening step. -/
@[blueprint "thm:rh-companion-companionunitary-imp-ramanujan"]
theorem companionUnitary_imp_ramanujan (h : CompanionUnitary) {p : ℕ} (hp : p.Prime) {y : ℝ} (hy : 1 < y)
    {v : ℝ → ℝ} (hv : IsWindow y v) (hTv : IsWindow y (heckeW p v)) (hM : poleMoment v = 0) :
    weilForm y (heckeW p v) ≤ 4 * p * weilForm y v := by p2m_exact_reverting @P2MW.S_RH_Companion_companionUnitary_imp_ramanujan.solution

end

end RH.Companion
