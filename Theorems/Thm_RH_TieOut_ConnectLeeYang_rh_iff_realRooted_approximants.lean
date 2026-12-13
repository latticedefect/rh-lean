-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.ConnectLeeYang.rh_iff_realRooted_approximants
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_ConnectLeeYang_rh_iff_realRooted_approximants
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.ConnectLeeYang.rh_iff_realRooted_approximants`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.ConnectLeeYang.rh_iff_realRooted_approximants` to the root's statement. -/
@[blueprint "thm:rh-tieout-connectleeyang-rh-iff-realrooted-approximants"]
theorem RH.TieOut.ConnectLeeYang.rh_iff_realRooted_approximants (h : RiemannHypothesis) :
    ∃ (F : ℕ → ℂ → ℂ),
      (∀ (k : ℕ), Differentiable ℂ (F k)) ∧
        (∀ (k : ℕ) (z : ℂ), F k z = 0 → z.im = 0) ∧
          TendstoLocallyUniformly F RH.ConnectLeeYang.xiLine Filter.atTop := by p2m_exact_reverting @P2MW.S_RH_TieOut_ConnectLeeYang_rh_iff_realRooted_approximants.solution

end
