-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.rh_of_leeYang_approximants_vitali
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_rh_of_leeYang_approximants_vitali
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.VitaliLeeYang

noncomputable section
open Complex Filter Topology Metric Set
open RH.ConnectLeeYang (xiLine)

/-- Lee–Yang approximants `c k · P k (e^{i σ_k t})` (`P k` zero-free in the open unit disc, zeros closed under
`z ↦ 1/z̄`), locally bounded at every point, converging to `Ξ` on a real segment, give RH.
Proof path: `RH.ConnectLeeYang.rh_of_leeYang_approximants` with its convergence from Vitali. -/
@[blueprint "thm:rh-vitalileeyang-rh-of-leeyang-approximants-vitali"]
theorem rh_of_leeYang_approximants_vitali (P : ℕ → ℂ → ℂ) (hPd : ∀ k, Differentiable ℂ (P k))
    (c : ℕ → ℂ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hLY : ∀ k z, ‖z‖ < 1 → P k z ≠ 0)
    (hSI : ∀ k z, z ≠ 0 → P k z = 0 → P k ((starRingEnd ℂ z)⁻¹) = 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖c k * P k (Complex.exp (I * (σ k : ℂ) * z))‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => c k * P k (Complex.exp (I * (σ k : ℂ) * t))) atTop
      (𝓝 (xiLine t))) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_rh_of_leeYang_approximants_vitali.solution

end

end RH.VitaliLeeYang
