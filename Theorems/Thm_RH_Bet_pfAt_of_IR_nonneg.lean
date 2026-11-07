-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.pfAt_of_IR_nonneg
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_pfAt_of_IR_nonneg
import Definitions.Def_RH_DoorsMisc_Bet
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- If `Tcut x ≤ T` and `0 ≤ IR x T g` for every window `g` of level `x` with zero pole moment, then `PFAt x`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the splitting of the Weil form into a low-frequency part and a high-frequency tail, the tail vanishing and the low-frequency part tending to the Weil form. -/
@[blueprint "thm:rh-bet-pfat-of-ir-nonneg"]
theorem pfAt_of_IR_nonneg {x T : ℝ} (hT : Tcut x ≤ T)
    (h : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ IR x T g) : PFAt x := by p2m_exact_reverting @P2MW.S_RH_Bet_pfAt_of_IR_nonneg.solution

end

end RH.Bet
