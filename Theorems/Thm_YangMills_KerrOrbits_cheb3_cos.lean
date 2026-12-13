-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.cheb3_cos
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_cheb3_cos
import Definitions.Def_U64_KerrOrbits
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace

/-- At a real angle: `cheb3 (2cos φ) = 2cos 3φ`. -/
@[blueprint "thm:yangmills-kerrorbits-cheb3-cos"]
theorem cheb3_cos (φ : ℝ) : cheb3 (2 * Real.cos φ) = 2 * Real.cos (3 * φ) := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_cheb3_cos.solution

end

end YangMills.KerrOrbits
