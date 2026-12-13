-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.spin_param
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_spin_param
import Definitions.Def_U64_KerrOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace
variable {x y : ℝ}

/-- **The spin is `1/cosh τ`**: `a²/M² = 1/cosh² τ`. -/
@[blueprint "thm:yangmills-kerrorbits-spin-param"]
theorem spin_param {g : ℝ} (hg : 0 < g) (τ : ℝ) :
    spinSq (g * Real.exp τ) (g * Real.exp (-τ)) / mass (g * Real.exp τ) (g * Real.exp (-τ)) ^ 2 =
      1 / Real.cosh τ ^ 2 := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_spin_param.solution

end

end YangMills.KerrOrbits
