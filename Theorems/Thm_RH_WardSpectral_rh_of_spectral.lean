-- GENERATED statement from intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/kerr superradiance: WardSpectral) :: RH.WardSpectral.rh_of_spectral
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean; laid out at the pin as module Plans.Nov08.KerrWardSpectral = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WardSpectral_rh_of_spectral
import Definitions.Def_U63_KerrWardSpectral
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.WardSpectral

section
open MeasureTheory Complex RH.Thesis

/-- **Spectral positivity gives RH** through the `photonFree_iff_rh`.
Proof path: the Källén–Lehmann step closes the photon-free route. -/
@[blueprint "thm:rh-wardspectral-rh-of-spectral"]
theorem rh_of_spectral (h : SpectralPositivity) : RH.Thesis.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_WardSpectral_rh_of_spectral.solution

end

end RH.WardSpectral
