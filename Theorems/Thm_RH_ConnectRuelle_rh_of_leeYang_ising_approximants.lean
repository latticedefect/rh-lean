-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.rh_of_leeYang_ising_approximants
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_rh_of_leeYang_ising_approximants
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

/-- If centered Lee-Yang Ising approximants `wZ (n k) (J k) (β k) (σ k) (ω k) (c k)` with `β, σ, ω > 0`, `J` nonnegative symmetric, `c ≠ 0` converge locally uniformly to `xiLine`, then the Riemann Hypothesis holds. Proof path: rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — the conclusion of this route: xiLine as a locally uniform limit of centered ferromagnetic Ising partition functions gives RH. -/
@[blueprint "thm:rh-connectruelle-rh-of-leeyang-ising-approximants"]
theorem rh_of_leeYang_ising_approximants
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (ω : ∀ k, Fin (n k) → ℝ)
    (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hω : ∀ k i, 0 < ω k i) (hc : ∀ k, c k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t) xiLine atTop) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_rh_of_leeYang_ising_approximants.solution

end

end RH.ConnectRuelle
