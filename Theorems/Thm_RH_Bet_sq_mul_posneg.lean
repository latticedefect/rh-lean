-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.sq_mul_posneg
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_sq_mul_posneg
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Bet

section
open MeasureTheory
open scoped ArithmeticFunction

/-- `a * K = a * max K 0 - a * max (-K) 0` for reals `a, K`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the positive and negative parts of the kernel, writing the Weil form as a difference of two integrals. -/
@[blueprint "thm:rh-bet-sq-mul-posneg"]
theorem sq_mul_posneg (a K : ℝ) : a * K = a * max K 0 - a * max (-K) 0 := by p2m_exact_reverting @P2MW.S_RH_Bet_sq_mul_posneg.solution

end

end RH.Bet
