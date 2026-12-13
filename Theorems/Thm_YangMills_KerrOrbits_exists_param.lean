-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.exists_param
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_exists_param
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace
variable {x y : ℝ}

/-- Two positive numbers are `g e^τ` and `g e^{−τ}`. -/
@[blueprint "thm:yangmills-kerrorbits-exists-param"]
theorem exists_param (hx : 0 < x) (hy : 0 < y) :
    ∃ g τ : ℝ, 0 < g ∧ x = g * Real.exp τ ∧ y = g * Real.exp (-τ) := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_exists_param.solution

end

end YangMills.KerrOrbits
