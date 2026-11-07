-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.not_leakAt_of_window
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_not_leakAt_of_window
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
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction
open Filter Topology

/-- For a nonzero photon-free window G at level x0 > 1, there is T0 > 0 such that LeakAt x T fails for all x ≥ x0 and T ≥ T0. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the leakage estimates for windows, including that no uniform leakage constant exists. -/
@[blueprint "thm:rh-bet-not-leakat-of-window"]
theorem not_leakAt_of_window {x0 : ℝ} (hx0 : 1 < x0) {G : ℝ → ℝ} (hG : IsWindow x0 G)
    (hp : poleMoment G = 0) (hpos : 0 < ∫ w, G w ^ 2) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ x, x0 ≤ x → ∀ T, T0 ≤ T → ¬ LeakAt x T := by p2m_exact_reverting @P2MW.S_RH_Bet_not_leakAt_of_window.solution

end

end RH.Bet
