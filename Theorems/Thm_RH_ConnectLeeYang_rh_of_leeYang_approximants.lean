-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.rh_of_leeYang_approximants
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_rh_of_leeYang_approximants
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- If entire functions `P k` satisfy the Lee–Yang condition (no zero in the open unit disc, zero set closed under `z ↦ 1/conj z`), and `c k * P k (exp (I σ_k t))` converges locally uniformly to `xiLine`, then the Riemann Hypothesis holds. Proof path: rh_of_leeYang_approximants (Lee-Yang self-inversive approximants P_k(e^{i sigma_k t}) converging locally uniformly to xiLine imply RH) — the conclusion of this route: Lee-Yang approximants of xiLine imply RH. -/
@[blueprint "thm:rh-connectleeyang-rh-of-leeyang-approximants"]
theorem rh_of_leeYang_approximants (P : ℕ → ℂ → ℂ) (hPd : ∀ k, Differentiable ℂ (P k))
    (c : ℕ → ℂ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hLY : ∀ k z, ‖z‖ < 1 → P k z ≠ 0)
    (hSI : ∀ k z, z ≠ 0 → P k z = 0 → P k ((starRingEnd ℂ z)⁻¹) = 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => c k * P k (Complex.exp (I * (σ k : ℂ) * t))) xiLine atTop) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_rh_of_leeYang_approximants.solution

end

end RH.ConnectLeeYang
