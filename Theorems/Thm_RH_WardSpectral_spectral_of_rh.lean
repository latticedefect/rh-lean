-- GENERATED statement from intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/kerr superradiance: WardSpectral) :: RH.WardSpectral.spectral_of_rh
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean; laid out at the pin as module Plans.Nov08.KerrWardSpectral = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WardSpectral_spectral_of_rh
import Definitions.Def_U63_KerrWardSpectral
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.WardSpectral

section
open MeasureTheory Complex RH.Thesis

/-- **RH gives spectral positivity**, with `μ = δ₀` and `F g = √(weilForm x g)`: the step is equivalent to RH.
Proof path: shows the spectral form is a restatement unless `F` and `μ` come from elsewhere. -/
@[blueprint "thm:rh-wardspectral-spectral-of-rh"]
theorem spectral_of_rh (h : RH.Thesis.RiemannHypothesis) : SpectralPositivity := by p2m_exact_reverting @P2MW.S_RH_WardSpectral_spectral_of_rh.solution

end

end RH.WardSpectral
