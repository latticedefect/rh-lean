-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean@a2aecd06 (whole file; commit a2aecd06, finite-field RH for the Klein quartic and Bolza curve (decide +kernel data)) :: RH.Plans.RHCurves.klein_hasse_weil_counts
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean; laid out at the pin as module Plans.Nov02.PointCounts = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_klein_hasse_weil_counts
import Definitions.Def_RH_Triangle_PointCounts
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Defs

namespace RH.RHCurves

section
open Finset

/-- For each prime p in {2, 3, 5, 11, 13, 17, 19, 23, 29, 31}, the explicit point count N = kleinCount p of the Klein quartic satisfies the Hasse–Weil inequality (p + 1 - N)² ≤ 4·3²·p (genus 3). -/
@[blueprint "thm:rh-rhcurves-klein-hasse-weil-counts"]
theorem klein_hasse_weil_counts :
    ((2 : ℤ) + 1 - kleinCount 2) ^ 2 ≤ 4 * 3 ^ 2 * 2 ∧
    ((3 : ℤ) + 1 - kleinCount 3) ^ 2 ≤ 4 * 3 ^ 2 * 3 ∧
    ((5 : ℤ) + 1 - kleinCount 5) ^ 2 ≤ 4 * 3 ^ 2 * 5 ∧
    ((11 : ℤ) + 1 - kleinCount 11) ^ 2 ≤ 4 * 3 ^ 2 * 11 ∧
    ((13 : ℤ) + 1 - kleinCount 13) ^ 2 ≤ 4 * 3 ^ 2 * 13 ∧
    ((17 : ℤ) + 1 - kleinCount 17) ^ 2 ≤ 4 * 3 ^ 2 * 17 ∧
    ((19 : ℤ) + 1 - kleinCount 19) ^ 2 ≤ 4 * 3 ^ 2 * 19 ∧
    ((23 : ℤ) + 1 - kleinCount 23) ^ 2 ≤ 4 * 3 ^ 2 * 23 ∧
    ((29 : ℤ) + 1 - kleinCount 29) ^ 2 ≤ 4 * 3 ^ 2 * 29 ∧
    ((31 : ℤ) + 1 - kleinCount 31) ^ 2 ≤ 4 * 3 ^ 2 * 31 := by p2m_exact_reverting @P2MW.S_RH_RHCurves_klein_hasse_weil_counts.solution

end

end RH.RHCurves
