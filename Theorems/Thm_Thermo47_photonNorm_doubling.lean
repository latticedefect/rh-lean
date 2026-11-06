-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.photonNorm_doubling
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_photonNorm_doubling
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For natural ℓ>0 the normalised photon eigenvalue obeys $a(2e)=a(e)^2-2$. -/
@[blueprint "thm:thermo47-photonnorm-doubling"]
theorem photonNorm_doubling (ℓ e : ℕ) (hℓ : 0 < ℓ) :
    photonNorm ℓ (2 * e) = (photonNorm ℓ e) ^ 2 - 2 := by p2m_exact_reverting @P2MW.S_Thermo47_photonNorm_doubling.solution

end

end Thermo47
