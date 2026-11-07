-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean@a2aecd06 (whole file; commit a2aecd06, finite-field RH for the Klein quartic and Bolza curve (decide +kernel data)) :: RH.Plans.RHCurves.bolza_weil2_5
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean; laid out at the pin as module Plans.Nov02.PointCounts = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_bolza_weil2_5
import Definitions.Def_RH_Triangle_PointCounts
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.ZMod.Defs

namespace RH.RHCurves

section
open Finset

/-- For the Bolza curve and p = 5 with N₁ = bolzaCount 5 and N₂ = bolzaCount2 5 2, the parity condition parityOk holds and the integer Weil condition weil2_ok holds for e₁ = p + 1 - N₁ and e₂ = ((p + 1 - N₁)² - (p² + 1 - N₂))/2. -/
@[blueprint "thm:rh-rhcurves-bolza-weil2-5"]
theorem bolza_weil2_5 : parityOk 5 (bolzaCount 5) (bolzaCount2 5 2) ∧
    weil2_ok 5 (e1 5 (bolzaCount 5)) (e2 5 (bolzaCount 5) (bolzaCount2 5 2)) := by p2m_exact_reverting @P2MW.S_RH_RHCurves_bolza_weil2_5.solution

end

end RH.RHCurves
