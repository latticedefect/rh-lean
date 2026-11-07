-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/Composites.lean@3fa75e06 (whole file; commit 3fa75e06, the stage door through the hub, and onto widen_core) :: RH.ConnectLeeYang.leaf_of_leeYang_stages
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/Composites.lean; laid out at the pin as module Plans.Nov01.ConnectLeeYang.Composites = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_leaf_of_leeYang_stages
import Definitions.Def_RH_Hub
import Definitions.Def_RH_LeeYangHurwitz_Stage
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
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnectLeeYang

section
open Filter
variable (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
  (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
  (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
  (hconv : TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) L atTop {s : ℂ | 1 / 2 < s.re})
include ha hL hL2 hLζ hconv

/-- Under the Lee-Yang stage hypotheses (coefficients `a p ^ 2 ≤ 4 p`, an analytic `L` on `Re s > 1/2` with `L 2 ≠ 0`, vanishing at the zeta zeros there, and `stage a` converging locally uniformly to `L`), zeta has no zero with `Re s > 1/2`. Proof path: riemannHypothesis_of_leeYang_stages (Lee-Yang stage convergence to an analytic limit L on Re s > 1/2 with L(2) nonzero and L vanishing at the zeta zeros implies RH) — the same stage hypotheses give the Leaf statement, that zeta has no zero with Re s > 1/2. -/
@[blueprint "thm:rh-connectleeyang-leaf-of-leeyang-stages"]
theorem leaf_of_leeYang_stages : RH.Hub.Leaf := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_leaf_of_leeYang_stages.solution

end

end RH.ConnectLeeYang
