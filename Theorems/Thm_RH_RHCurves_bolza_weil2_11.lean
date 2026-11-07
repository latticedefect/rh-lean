-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean@a2aecd06 (whole file; commit a2aecd06, finite-field RH for the Klein quartic and Bolza curve (decide +kernel data)) :: RH.Plans.RHCurves.bolza_weil2_11
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean; laid out at the pin as module Plans.Nov02.PointCounts = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_bolza_weil2_11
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

/-- For the Bolza curve and p = 11 with N₁ = bolzaCount 11 and N₂ = bolzaCount2 11 2, the parity condition parityOk holds and the integer Weil condition weil2_ok holds for e₁ = p + 1 - N₁ and e₂ = ((p + 1 - N₁)² - (p² + 1 - N₂))/2. -/
@[blueprint "thm:rh-rhcurves-bolza-weil2-11"]
theorem bolza_weil2_11 : parityOk 11 (bolzaCount 11) (bolzaCount2 11 2) ∧
    weil2_ok 11 (e1 11 (bolzaCount 11)) (e2 11 (bolzaCount 11) (bolzaCount2 11 2)) := by p2m_exact_reverting @P2MW.S_RH_RHCurves_bolza_weil2_11.solution

end

end RH.RHCurves
