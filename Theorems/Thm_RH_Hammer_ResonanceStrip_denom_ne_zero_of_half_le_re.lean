-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean@c7492c41 (whole file; commit c7492c41, zeros at s = rho/2: squeezing toward Re s = 1/2 cannot see RH) :: RH.Plans.Hammer.ResonanceStrip.denom_ne_zero_of_half_le_re
-- (intake copy intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean; laid out at the pin as module Plans.Nov05.Hammer.ResonanceStrip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_ResonanceStrip_denom_ne_zero_of_half_le_re
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Hammer.ResonanceStrip

section
open Complex

/-- If `Re s ≥ 1/2` and `2 * s ≠ 1`, then `completedRiemannZeta (2 * s) ≠ 0`. Proof path: none (obstruction for the surface-spectrum squeeze, RH.LPMargin.phi; no door) — Lambda(2s)!=0 for Re s>=1/2, s!=1/2: the squeeze half-plane is resonance-free unconditionally -/
@[blueprint "thm:rh-hammer-resonancestrip-denom-ne-zero-of-half-le-re"]
theorem denom_ne_zero_of_half_le_re {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : 2 * s ≠ 1) :
    completedRiemannZeta (2 * s) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_ResonanceStrip_denom_ne_zero_of_half_le_re.solution

end

end RH.Hammer.ResonanceStrip
