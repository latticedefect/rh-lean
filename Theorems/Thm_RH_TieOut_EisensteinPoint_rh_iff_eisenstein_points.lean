-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.EisensteinPoint.rh_iff_eisenstein_points
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_EisensteinPoint_rh_iff_eisenstein_points
import Definitions.Def_RH_Rung_EisensteinPoint
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.EisensteinPoint.rh_iff_eisenstein_points`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.EisensteinPoint.rh_iff_eisenstein_points` to the root's statement. -/
@[blueprint "thm:rh-tieout-eisensteinpoint-rh-iff-eisenstein-points"]
theorem RH.TieOut.EisensteinPoint.rh_iff_eisenstein_points (h : RiemannHypothesis) :
    ∀ (D : ℝ),
      2 < D → D ≤ 4 → ∀ (t : ℝ), RH.EisensteinPoint.eisL ((↑D : ℂ) / 4) (1 / 2 + (↑t : ℂ) * Complex.I) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_TieOut_EisensteinPoint_rh_iff_eisenstein_points.solution

end
