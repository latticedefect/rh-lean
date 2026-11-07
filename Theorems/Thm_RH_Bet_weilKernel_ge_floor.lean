-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.weilKernel_ge_floor
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_weilKernel_ge_floor
import Definitions.Def_RH_DoorsMisc_Bet
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- For τ ≥ 0, the Weil kernel at level x is at least -(5.39 + 2 S(x)). Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — an explicit high-frequency dominance threshold for the kernel k − 2P_x, together with a lower bound on the low-frequency part. -/
@[blueprint "thm:rh-bet-weilkernel-ge-floor"]
theorem weilKernel_ge_floor (x : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : -(5.39 + 2 * Sx x) ≤ weilKernel x τ := by p2m_exact_reverting @P2MW.S_RH_Bet_weilKernel_ge_floor.solution

end

end RH.Bet
