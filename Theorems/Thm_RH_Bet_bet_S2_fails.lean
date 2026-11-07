-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.bet_S2_fails
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_bet_S2_fails
import Definitions.Def_RH_DoorsMisc_Bet
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- There is `T0 > 0` such that for all `x ≥ exp 8` and `T ≥ T0`, `LeakAt x T` is false. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the leakage estimates for windows, including that no uniform leakage constant exists. -/
@[blueprint "thm:rh-bet-bet-s2-fails"]
theorem bet_S2_fails :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ x : ℝ, Real.exp 8 ≤ x → ∀ T : ℝ, T0 ≤ T → ¬ LeakAt x T := by p2m_exact_reverting @P2MW.S_RH_Bet_bet_S2_fails.solution

end

end RH.Bet
