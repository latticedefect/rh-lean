-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Paths.Shedding.leaf_iff_shed
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Paths_Shedding_leaf_iff_shed
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Paths.Shedding.leaf_iff_shed`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`. On the proof path it ties `RH.Paths.Shedding.leaf_iff_shed` to the root's statement. -/
@[blueprint "thm:rh-tieout-paths-shedding-leaf-iff-shed"]
theorem RH.TieOut.Paths.Shedding.leaf_iff_shed (h : RiemannHypothesis) :
    ∀ (s : ℂ), 1 / 2 < s.re → s ≠ 1 → RH.Thesis.GraphCasimir.casimir s * completedRiemannZeta₀ s ≠ 1 := by p2m_exact_reverting @P2MW.S_RH_TieOut_Paths_Shedding_leaf_iff_shed.solution

end
