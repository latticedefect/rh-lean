-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.WardSpectral.spectral_iff_rh
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_WardSpectral_spectral_iff_rh
import Definitions.Def_U63_KerrWardSpectral
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.WardSpectral.spectral_iff_rh`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH`. On the proof path it ties `RH.WardSpectral.spectral_iff_rh` to the root's statement. -/
@[blueprint "thm:rh-tieout-wardspectral-spectral-iff-rh"]
theorem RH.TieOut.WardSpectral.spectral_iff_rh (h : RiemannHypothesis) :
    RH.WardSpectral.SpectralPositivity := by p2m_exact_reverting @P2MW.S_RH_TieOut_WardSpectral_spectral_iff_rh.solution

end
