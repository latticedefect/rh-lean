-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/PrimonStages.lean@3fa75e06 (whole file; commit 3fa75e06, rh_of_primon_stages) :: RH.ConnectRuelle.rh_of_primon_stages
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonStages.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonStages = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_rh_of_primon_stages
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.Ruelle.PrimonFerromagnet

/-- If `L` is analytic on `Re s > 1/2`, `L 2 ≠ 0`, `L` vanishes at every zero of zeta with `Re s > 1/2`, `s ≠ 1`, and prime-fugacity coupled Lee–Yang ferromagnet stages (with `β > 0`, `J` nonnegative symmetric, `p i > 1`) converge locally uniformly to `L` on `Re s > 1/2`, then the Riemann Hypothesis holds. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — the conclusion of this route: coupled primon stages converging to an analytic limit L with L(2) nonzero that vanishes at the zeta zeros give RH. -/
@[blueprint "thm:rh-connectruelle-rh-of-primon-stages"]
theorem rh_of_primon_stages (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ) (p : ∀ k, Fin (n k) → ℝ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hp : ∀ k i, 1 < p k i)
    (hconv : TendstoLocallyUniformlyOn (fun k s => primonZ (n k) (J k) (β k) (p k) s) L atTop
      {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_rh_of_primon_stages.solution

end

end RH.ConnectRuelle
