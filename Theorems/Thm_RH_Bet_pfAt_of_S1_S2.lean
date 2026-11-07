-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.pfAt_of_S1_S2
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_pfAt_of_S1_S2
import Definitions.Def_RH_DoorsMisc_Bet
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- If `0 < T` and `LeakAt x T` holds, then photon-free positivity holds at level x. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the implication from the two dominance bounds to photon-free positivity under a leakage-constant hypothesis. -/
@[blueprint "thm:rh-bet-pfat-of-s1-s2"]
theorem pfAt_of_S1_S2 {x T : ℝ} (hT : 0 < T) (h : LeakAt x T) : PFAt x := by p2m_exact_reverting @P2MW.S_RH_Bet_pfAt_of_S1_S2.solution

end

end RH.Bet
