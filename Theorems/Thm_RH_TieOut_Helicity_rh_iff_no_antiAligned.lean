-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Helicity.rh_iff_no_antiAligned
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Helicity_rh_iff_no_antiAligned
import Definitions.Def_RH_Triangle_FoldOrbits
import Definitions.Def_U63_ConnesQuadHelicity
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Helicity.rh_iff_no_antiAligned`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Helicity.rh_iff_no_antiAligned` to the root's statement. -/
@[blueprint "thm:rh-tieout-helicity-rh-iff-no-antialigned"]
theorem RH.TieOut.Helicity.rh_iff_no_antiAligned (h : RiemannHypothesis) :
    ∀ (ρ : ℂ), RH.FoldOrbits.StripZero ρ → 0 ≤ RH.Helicity.helicity ρ := by p2m_exact_reverting @P2MW.S_RH_TieOut_Helicity_rh_iff_no_antiAligned.solution

end
