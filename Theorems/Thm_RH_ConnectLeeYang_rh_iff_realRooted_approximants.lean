-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.rh_iff_realRooted_approximants
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_rh_iff_realRooted_approximants
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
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

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- The Riemann Hypothesis holds iff there are entire functions `F k` with only real zeros that converge locally uniformly to `xiLine` (the function `t ↦ ξ(1/2 + i t)`). Proof path: rh_iff_realRooted_approximants (RH holds exactly when xiLine is a locally uniform limit of entire functions with only real zeros) — the real-zero reformulation of RH, in both directions. -/
@[blueprint "thm:rh-connectleeyang-rh-iff-realrooted-approximants"]
theorem rh_iff_realRooted_approximants :
    _root_.RiemannHypothesis ↔
      ∃ F : ℕ → ℂ → ℂ, (∀ k, Differentiable ℂ (F k)) ∧ (∀ k z, F k z = 0 → z.im = 0) ∧
        TendstoLocallyUniformly F xiLine atTop := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_rh_iff_realRooted_approximants.solution

end

end RH.ConnectLeeYang
