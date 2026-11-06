-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.photonNorm_eq
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_photonNorm_eq
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For natural `ℓ > 0` and `e`, `photonNorm ℓ e = √ℓ ^ e + (√ℓ ^ e)⁻¹`. -/
@[blueprint "thm:thermo47-photonnorm-eq"]
theorem photonNorm_eq (ℓ e : ℕ) (hℓ : 0 < ℓ) :
    photonNorm ℓ e = (Real.sqrt ℓ) ^ e + ((Real.sqrt ℓ) ^ e)⁻¹ := by p2m_exact_reverting @P2MW.S_Thermo47_photonNorm_eq.solution

end

end Thermo47
