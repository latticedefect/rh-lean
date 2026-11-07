-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.rh_of_leeYang_ising_diagonal
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_rh_of_leeYang_ising_diagonal
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.ConnectLeeYang

/-- If diagonal ($\omega_i=1$) centered Ising approximants $c_ke^{-i\sigma_kn_kt/2}Z(e^{i\sigma_kt})$ with $\beta_k,\sigma_k>0$, $J_k\ge0$ symmetric, $c_k\ne0$ converge locally uniformly to $\Xi$, then the Riemann Hypothesis holds. Proof path: rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — the case where every frequency omega equals 1. -/
@[blueprint "thm:rh-connectruelle-rh-of-leeyang-ising-diagonal"]
theorem rh_of_leeYang_ising_diagonal
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => wZ (n k) (J k) (β k) (σ k) (fun _ => 1) (c k) t) xiLine atTop) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_rh_of_leeYang_ising_diagonal.solution

end

end RH.ConnectRuelle
