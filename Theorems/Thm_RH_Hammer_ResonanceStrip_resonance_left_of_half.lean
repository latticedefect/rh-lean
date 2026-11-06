-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean@c7492c41 (whole file; commit c7492c41, zeros at s = rho/2: squeezing toward Re s = 1/2 cannot see RH) :: RH.Plans.Hammer.ResonanceStrip.resonance_left_of_half
-- (intake copy intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean; laid out at the pin as module Plans.Nov05.Hammer.ResonanceStrip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_ResonanceStrip_resonance_left_of_half
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Hammer.ResonanceStrip

section
open Complex

/-- If `2 * s ≠ 1` and `completedRiemannZeta (2 * s) = 0`, then `Re s < 1/2`. Proof path: none (obstruction for the surface-spectrum squeeze, RH.LPMargin.phi; no door) — a zeta-resonance at s!=1/2 has Re s<1/2 -/
@[blueprint "thm:rh-hammer-resonancestrip-resonance-left-of-half"]
theorem resonance_left_of_half {s : ℂ} (hs1 : 2 * s ≠ 1) (h : completedRiemannZeta (2 * s) = 0) : s.re < 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_ResonanceStrip_resonance_left_of_half.solution

end

end RH.Hammer.ResonanceStrip
