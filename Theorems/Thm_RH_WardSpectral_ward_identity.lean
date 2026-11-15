-- GENERATED statement from intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/kerr superradiance: WardSpectral) :: RH.WardSpectral.ward_identity
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean; laid out at the pin as module Plans.Nov08.KerrWardSpectral = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WardSpectral_ward_identity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.WardSpectral

section
open MeasureTheory Complex

/-- **The Ward identity**, with `∂ₛK_L(s)` written as `∫₀^L −e^{(1−s)u} du`:
`−(s − 1) ∫₀^L −e^{(1−s)u} du = 1 − e^{(1−s)L}`.
Proof path: the photon subtraction is exact: the level factor `1 − P^{1−s}` is the counterterm's derivative. -/
@[blueprint "thm:rh-wardspectral-ward-identity"]
theorem ward_identity (L : ℝ) (s : ℂ) :
    -(s - 1) * ∫ u in (0 : ℝ)..L, -Complex.exp ((1 - s) * u) = 1 - Complex.exp ((1 - s) * L) := by p2m_exact_reverting @P2MW.S_RH_WardSpectral_ward_identity.solution

end

end RH.WardSpectral
