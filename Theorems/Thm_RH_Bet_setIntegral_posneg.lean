-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.setIntegral_posneg
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_setIntegral_posneg
import Definitions.Def_RH_DoorsMisc_Bet
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- For a window `g` and measurable `s ⊆ (0,∞)`, `∫_s ĝ^2 * weilKernel = ∫_s ĝ^2 * Kpos - ∫_s ĝ^2 * Kneg`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the positive and negative parts of the kernel, writing the Weil form as a difference of two integrals. -/
@[blueprint "thm:rh-bet-setintegral-posneg"]
theorem setIntegral_posneg {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (x : ℝ) {s : Set ℝ}
    (hs : s ⊆ Set.Ioi 0) (hms : MeasurableSet s) :
    ∫ τ in s, cosTransform g τ ^ 2 * weilKernel x τ
      = (∫ τ in s, cosTransform g τ ^ 2 * Kpos x τ) - ∫ τ in s, cosTransform g τ ^ 2 * Kneg x τ := by p2m_exact_reverting @P2MW.S_RH_Bet_setIntegral_posneg.solution

end

end RH.Bet
