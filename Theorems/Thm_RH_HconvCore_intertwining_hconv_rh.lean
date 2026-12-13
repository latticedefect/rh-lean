-- GENERATED statement from intake/raw/plans_2026-11-21/hconv/HconvCore.lean@d15c74e78 (whole file; commit d15c74e78, plans 2026-11-21/hconv: HconvCore) :: RH.HconvCore.intertwining_hconv_rh
-- (intake copy intake/raw/plans_2026-11-21/hconv/HconvCore.lean; laid out at the pin as module Plans.Nov21.HconvCore = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HconvCore_intertwining_hconv_rh
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.HconvCore

noncomputable section
open Filter Topology RH.Thesis RH.BrandtLatch RH.BoundGivesHeat

/-- **The realisation door's convergence alone gives RH.** Nonnegative numbers `N k y v` (inner products) converging
to `W(v)` on every window of every level `y > 1` give the stability hypothesis, hence RH; no intertwining and no cusp
condition is used. -/
@[blueprint "thm:rh-hconvcore-intertwining-hconv-rh"]
theorem intertwining_hconv_rh (N : ℕ → ℝ → (ℝ → ℝ) → ℝ) (hN : ∀ k y v, 0 ≤ N k y v)
    (hconv : ∀ y v, 1 < y → IsWindow y v → Tendsto (fun k => N k y v) atTop (𝓝 (weilForm y v))) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_HconvCore_intertwining_hconv_rh.solution

end

end RH.HconvCore
