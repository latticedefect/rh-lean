-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean@aed017b (namespace RH.Thesis.GoldenHighFreq) :: RH.Thesis.GoldenHighFreq.no_positive_floor
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean; laid out at the pin as module Plans.Oct31.GoldenHighFreq = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenHighFreq_no_positive_floor
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.GoldenHighFreq

open MeasureTheory

/-- **No positive floor at high frequency.** -/
@[blueprint "thm:thesis-goldenhighfreq-no-positive-floor"]
theorem no_positive_floor (s : Finset ℕ) (c a : ℕ → ℝ) (ha : ∀ n ∈ s, 0 < a n) {τ₁ ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ τ, τ₁ ≤ τ → ε ≤ ∑ n ∈ s, c n * Real.cos (τ * a n) := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenHighFreq_no_positive_floor.solution

end RH.Thesis.GoldenHighFreq
