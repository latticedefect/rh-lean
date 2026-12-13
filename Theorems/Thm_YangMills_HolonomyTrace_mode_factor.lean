-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.mode_factor
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_mode_factor
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace

section
open Finset MeasureTheory

/-- **The factor of one winding mode.** The mode `u = x + iy` has the Haar weight `e^{−|u|²}` and the matter
weight `e^{z|u|²}`; relative to the measure alone the integral is `1/(1 − z)`. It diverges at `z = 1`. -/
@[blueprint "thm:yangmills-holonomytrace-mode-factor"]
theorem mode_factor {z : ℝ} (hz : z < 1) :
    (∫ x : ℝ, Real.exp (-(1 - z) * x ^ 2)) ^ 2 / (∫ x : ℝ, Real.exp (-1 * x ^ 2)) ^ 2 = 1 / (1 - z) := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_mode_factor.solution

end

end YangMills.HolonomyTrace
