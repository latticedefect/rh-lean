-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean@c7492c41 (whole file; commit c7492c41, zeros at s = rho/2: squeezing toward Re s = 1/2 cannot see RH) :: RH.Plans.Hammer.ResonanceStrip.zeta_resonance_strip
-- (intake copy intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean; laid out at the pin as module Plans.Nov05.Hammer.ResonanceStrip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_ResonanceStrip_zeta_resonance_strip
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Hammer.ResonanceStrip

section
open Complex

/-- For every nontrivial zero `ρ` of zeta, `Λ(2 * (ρ/2)) = 0` and `0 < Re(ρ/2) < 1/2`. Proof path: none (obstruction for the surface-spectrum squeeze, RH.LPMargin.phi; no door) — every zeta-resonance rho/2 of the modular-surface scattering matrix has 0<Re<1/2, on or off the line -/
@[blueprint "thm:rh-hammer-resonancestrip-zeta-resonance-strip"]
theorem zeta_resonance_strip {ρ : ℂ} (hρ : RH.Thesis.IsNontrivialZero ρ) :
    completedRiemannZeta (2 * (ρ / 2)) = 0 ∧ 0 < (ρ / 2).re ∧ (ρ / 2).re < 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_ResonanceStrip_zeta_resonance_strip.solution

end

end RH.Hammer.ResonanceStrip
