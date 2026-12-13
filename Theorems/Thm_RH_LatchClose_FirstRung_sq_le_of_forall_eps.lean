-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.sq_le_of_forall_eps
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_sq_le_of_forall_eps
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung

noncomputable section
open MeasureTheory Set RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

@[blueprint "thm:rh-latchclose-firstrung-sq-le-of-forall-eps"]
lemma sq_le_of_forall_eps {N E c : ℝ} (hN : 0 ≤ N) (hE : 0 ≤ E) (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → 2 * N ≤ ε * E + c / ε) : N ^ 2 ≤ c * E := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_sq_le_of_forall_eps.solution

end

end RH.LatchClose.FirstRung
