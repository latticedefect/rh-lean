-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.rh_of_siteProd_approximants
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_rh_of_siteProd_approximants
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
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

/-- If finite uncoupled Lee–Yang products `C k * siteProd (F k) (c k) (exp (I σ_k t))` with `c k i ^ 2 ≤ 4`, `σ k > 0`, `C k ≠ 0` converge locally uniformly to `xiLine`, then the Riemann Hypothesis holds. Proof path: rh_of_siteProd_approximants (locally uniform convergence of squeezed site products to xiLine implies RH) — the conclusion of this route: products of squeezed sites converging locally uniformly to xiLine give RH. -/
@[blueprint "thm:rh-connectleeyang-rh-of-siteprod-approximants"]
theorem rh_of_siteProd_approximants (F : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ k, ∀ i ∈ F k, c k i ^ 2 ≤ 4) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ)
    (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => C k * siteProd (F k) (c k) (Complex.exp (I * (σ k : ℂ) * t))) xiLine atTop) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_rh_of_siteProd_approximants.solution

end

end RH.ConnectLeeYang
