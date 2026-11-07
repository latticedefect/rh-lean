-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.pfAt_iff_full
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_pfAt_iff_full
import Definitions.Def_RH_DoorsMisc_Bet
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- Photon-free positivity at level x is equivalent to ∫ ĝ² K₋ ≤ ∫ ĝ² K₊ over (0,∞) for every window of level x with zero pole moment. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the equivalence of photon-free positivity at level x with the compensation inequality at every cut T ≥ T(x). -/
@[blueprint "thm:rh-bet-pfat-iff-full"]
theorem pfAt_iff_full (x : ℝ) : PFAt x ↔ ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Kneg x τ
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Kpos x τ := by p2m_exact_reverting @P2MW.S_RH_Bet_pfAt_iff_full.solution

end

end RH.Bet
