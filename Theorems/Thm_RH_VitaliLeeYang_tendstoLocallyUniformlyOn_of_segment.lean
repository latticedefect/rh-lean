-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_segment
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_tendstoLocallyUniformlyOn_of_segment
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
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.VitaliLeeYang

noncomputable section
open Complex Filter Topology Metric Set

/-- Vitali on an open preconnected `U` containing the closed real segment `[a, b]`: local bounds on `U` and
convergence on `(a, b)` give locally uniform convergence on `U`. Proof path: the half-plane doors. -/
@[blueprint "thm:rh-vitalileeyang-tendstolocallyuniformlyon-of-segment"]
theorem tendstoLocallyUniformlyOn_of_segment {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hpc : IsPreconnected U)
    (hF : ∀ k, DifferentiableOn ℂ (F k) U) (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C)
    {a b : ℝ} (hab : a < b) (hsegU : ∀ t ∈ Icc a b, (t : ℂ) ∈ U)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => F k t) atTop (𝓝 (f t))) :
    TendstoLocallyUniformlyOn F f atTop U := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_tendstoLocallyUniformlyOn_of_segment.solution

end

end RH.VitaliLeeYang
