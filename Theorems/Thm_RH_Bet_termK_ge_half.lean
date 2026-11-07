-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.termK_ge_half
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_termK_ge_half
import Definitions.Def_RH_Thesis_CC
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Bet

section
open MeasureTheory RH.Thesis
open scoped ArithmeticFunction

/-- If `n + 1/4 ≤ τ/2` then `1/(2(n+1)) ≤ RH.Thesis.CC.termK n τ`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — an explicit high-frequency dominance threshold for the kernel k − 2P_x, together with a lower bound on the low-frequency part. -/
@[blueprint "thm:rh-bet-termk-ge-half"]
theorem termK_ge_half {n : ℕ} {τ : ℝ} (h : (n : ℝ) + 1 / 4 ≤ τ / 2) :
    1 / (2 * ((n : ℝ) + 1)) ≤ RH.Thesis.CC.termK n τ := by p2m_exact_reverting @P2MW.S_RH_Bet_termK_ge_half.solution

end

end RH.Bet
