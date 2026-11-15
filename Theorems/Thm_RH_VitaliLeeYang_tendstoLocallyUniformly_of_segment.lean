-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.tendstoLocallyUniformly_of_segment
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_tendstoLocallyUniformly_of_segment
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.VitaliLeeYang

noncomputable section
open Complex Filter Topology Metric Set

/-- Vitali on `ℂ`: entire approximants, locally bounded at every point, converging on a real segment `(a, b)` to an
entire `f`, converge to `f` locally uniformly on `ℂ`. Proof path: the doors whose limit is `Ξ`. -/
@[blueprint "thm:rh-vitalileeyang-tendstolocallyuniformly-of-segment"]
theorem tendstoLocallyUniformly_of_segment {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, Differentiable ℂ (F k)) (hf : Differentiable ℂ f)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => F k t) atTop (𝓝 (f t))) :
    TendstoLocallyUniformly F f atTop := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_tendstoLocallyUniformly_of_segment.solution

end

end RH.VitaliLeeYang
