-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.tendstoLocallyUniformlyOn_halfPlane_of_segment
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_tendstoLocallyUniformlyOn_halfPlane_of_segment
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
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
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

/-- Vitali on `Re s > ½`: approximants holomorphic there, locally bounded at every point of it, converging to a
holomorphic `f` on a real segment `(a, b)` with `½ < a`, converge to `f` locally uniformly on `Re s > ½`.
Proof path: the doors whose limit is an `L` on the half-plane. -/
@[blueprint "thm:rh-vitalileeyang-tendstolocallyuniformlyon-halfplane-of-segment"]
theorem tendstoLocallyUniformlyOn_halfPlane_of_segment {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hf : DifferentiableOn ℂ f {s : ℂ | 1 / 2 < s.re})
    (hbd : ∀ x ∈ {s : ℂ | 1 / 2 < s.re},
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C)
    {a b : ℝ} (ha : 1 / 2 < a) (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => F k t) atTop (𝓝 (f t))) :
    TendstoLocallyUniformlyOn F f atTop {s : ℂ | 1 / 2 < s.re} := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_tendstoLocallyUniformlyOn_halfPlane_of_segment.solution

end

end RH.VitaliLeeYang
