-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.IR_nonneg_iff_local
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_IR_nonneg_iff_local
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

/-- For a window g, IR_T(g) ≥ 0 iff the negative-part integral over (0,T] is at most the positive-part integral over (0,T]. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the splitting of the Weil form into a low-frequency part and a high-frequency tail, the tail vanishing and the low-frequency part tending to the Weil form. -/
@[blueprint "thm:rh-bet-ir-nonneg-iff-local"]
theorem IR_nonneg_iff_local {x T : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    0 ≤ IR x T g ↔ ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * Kneg x τ
      ≤ ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * Kpos x τ := by p2m_exact_reverting @P2MW.S_RH_Bet_IR_nonneg_iff_local.solution

end

end RH.Bet
