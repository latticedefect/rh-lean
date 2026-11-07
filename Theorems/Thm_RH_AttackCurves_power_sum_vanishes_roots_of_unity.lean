-- GENERATED statement from intake/raw/plans_2026-11-03/attack_curves/Rankin.lean@28098772 (whole file; commit 28098772, Rankin closure and weil_rh_of_hodge (RH for curves from a Hodge hypothesis)) :: RH.AttackCurves.power_sum_vanishes_roots_of_unity
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rankin.lean; laid out at the pin as module Plans.Nov03.Rankin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_AttackCurves_power_sum_vanishes_roots_of_unity
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init

namespace RH.AttackCurves

section

/-- For `K ≥ 2` and `0 < n < K`, `Σ_{j<K} (R·exp(2πi/K)^j)^n = 0`. -/
@[blueprint "thm:rh-attackcurves-power-sum-vanishes-roots-of-unity"]
theorem power_sum_vanishes_roots_of_unity {K : ℕ} (hK : 2 ≤ K) {n : ℕ} (hn0 : 0 < n) (hnK : n < K) (R : ℂ) :
    ∑ j ∈ Finset.range K, (R * Complex.exp (2 * Real.pi * Complex.I / K) ^ j) ^ n = 0 := by p2m_exact_reverting @P2MW.S_RH_AttackCurves_power_sum_vanishes_roots_of_unity.solution

end

end RH.AttackCurves
