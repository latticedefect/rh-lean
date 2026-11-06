-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.orbit_ne_photonNorm
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_orbit_ne_photonNorm
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For natural `ℓ` and `k`, `photonNorm ℓ (2 ^ k) ≠ (cheb 3 k : ℝ)`, where `photonNorm ℓ e = (ℓ^e + 1) / √ℓ^e` and `cheb 3 k` is the orbit 3, 7, 47, 2207. -/
@[blueprint "thm:thermo47-orbit-ne-photonnorm"]
theorem orbit_ne_photonNorm (ℓ k : ℕ) : photonNorm ℓ (2 ^ k) ≠ (cheb 3 k : ℝ) := by p2m_exact_reverting @P2MW.S_Thermo47_orbit_ne_photonNorm.solution

end

end Thermo47
