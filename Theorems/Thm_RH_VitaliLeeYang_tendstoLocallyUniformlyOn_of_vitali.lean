-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_vitali
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_tendstoLocallyUniformlyOn_of_vitali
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
import Mathlib.Data.Set.Operations
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Notation
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.VitaliLeeYang

noncomputable section
open Complex Filter Topology Metric Set

/-- Vitali's theorem on an open preconnected `U`: holomorphic approximants, locally bounded at every point of `U`,
converging to a holomorphic `f` on a set accumulating at a point of `U`, converge to `f` locally uniformly on `U`.
Proof path: the general form behind every door below. -/
@[blueprint "thm:rh-vitalileeyang-tendstolocallyuniformlyon-of-vitali"]
theorem tendstoLocallyUniformlyOn_of_vitali {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hpc : IsPreconnected U)
    (hF : ∀ k, DifferentiableOn ℂ (F k) U) (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C)
    {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    (hfreq : ∃ᶠ z in 𝓝[≠] x₀, z ∈ U ∧ Tendsto (fun k => F k z) atTop (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f atTop U := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_tendstoLocallyUniformlyOn_of_vitali.solution

end

end RH.VitaliLeeYang
