-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.kernel_ineq_not_eventually
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean; laid out at the pin as module Plans.Oct31.KernelNotEventually = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenNotEventually_kernel_ineq_not_eventually
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.Thesis.GoldenNotEventually

open MeasureTheory RH.Thesis

/-- **The golden kernel inequality is never eventually true.** -/
@[blueprint "thm:thesis-goldennoteventually-kernel-ineq-not-eventually"]
theorem kernel_ineq_not_eventually {x : ℝ} (hx : 2 ≤ x ^ Real.goldenRatio) :
    ¬ ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ → (archKernel τ - archKernel (τ / Real.goldenRatio)) / 2
      ≤ primeCos 1 x τ - primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenNotEventually_kernel_ineq_not_eventually.solution

end RH.Thesis.GoldenNotEventually
