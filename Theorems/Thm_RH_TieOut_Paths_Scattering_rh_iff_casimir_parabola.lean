-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Paths.Scattering.rh_iff_casimir_parabola
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Paths_Scattering_rh_iff_casimir_parabola
import Definitions.Def_RH_Thesis_GraphCasimir
import Definitions.Def_RH_Triangle_Scattering
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Paths.Scattering.rh_iff_casimir_parabola`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Paths.Scattering.rh_iff_casimir_parabola` to the root's statement. -/
@[blueprint "thm:rh-tieout-paths-scattering-rh-iff-casimir-parabola"]
theorem RH.TieOut.Paths.Scattering.rh_iff_casimir_parabola (h : RiemannHypothesis) :
    ∀ (s : ℂ),
      0 < s.re →
        s.re < 1 / 2 →
          RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s →
            (RH.Thesis.GraphCasimir.casimir s).re = 3 / 16 + 4 * (RH.Thesis.GraphCasimir.casimir s).im ^ 2 := by p2m_exact_reverting @P2MW.S_RH_TieOut_Paths_Scattering_rh_iff_casimir_parabola.solution

end
