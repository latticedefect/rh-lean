-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean@c7492c41 (whole file; commit c7492c41, zeros at s = rho/2: squeezing toward Re s = 1/2 cannot see RH) :: RH.Plans.Hammer.ResonanceStrip.casimir_ne_photon
-- (intake copy intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean; laid out at the pin as module Plans.Nov05.Hammer.ResonanceStrip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_ResonanceStrip_casimir_ne_photon
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic

namespace RH.Hammer.ResonanceStrip

section
open Complex

/-- For every nontrivial zero $\rho$ of $\zeta$, $\rho(1-\rho)\ne0$. Proof path: none (obstruction for the surface-spectrum squeeze, RH.LPMargin.phi; no door) — a zero's Casimir is nonzero (never the photon's 0) -/
@[blueprint "thm:rh-hammer-resonancestrip-casimir-ne-photon"]
theorem casimir_ne_photon {ρ : ℂ} (hρ : RH.Thesis.IsNontrivialZero ρ) : ρ * (1 - ρ) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_ResonanceStrip_casimir_ne_photon.solution

end

end RH.Hammer.ResonanceStrip
