-- GENERATED statement from intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/kerr superradiance: WardSpectral) :: RH.WardSpectral.ward_photon
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean; laid out at the pin as module Plans.Nov08.KerrWardSpectral = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WardSpectral_ward_photon
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.WardSpectral

section
open MeasureTheory Complex

/-- **The level factor vanishes at the photon:** `1 − e^{(1−s)L} = 0` at `s = 1`.
Proof path: the Ward subtraction deletes the pole at `s = 1` and nothing else at that point. -/
@[blueprint "thm:rh-wardspectral-ward-photon"]
theorem ward_photon (L : ℝ) : 1 - Complex.exp ((1 - (1 : ℂ)) * L) = 0 := by p2m_exact_reverting @P2MW.S_RH_WardSpectral_ward_photon.solution

end

end RH.WardSpectral
