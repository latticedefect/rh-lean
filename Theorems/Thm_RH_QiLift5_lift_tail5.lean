-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: Lift5) :: RH.QiLift5.lift_tail5
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean; laid out at the pin as module Plans.Nov12.Lift5 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift5_lift_tail5
import Definitions.Def_U63_LevelFive
import Definitions.Def_U63_Lift5
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift5

noncomputable section
open RH.Thesis RH.QiLevelFive RH.Hammer.WeilCohnElkies

/-- **The tail.** For any data with `|c′| ≤ 0.136` and `Σ|d_j| ≤ 678`, the weighted inequality holds at every `τ ≥ 25`:
there `K₅(τ) ≥ 0.35` (`archKernel_ge_log_sharp`), `|c′ P₅(τ)| ≤ 0.017`, `(τ² + ¼)² ≥ 390000`. -/
@[blueprint "thm:rh-qilift5-lift-tail5"]
theorem lift_tail5 {M : ℕ} (d s : Fin M → ℝ) (cp : ℝ) (hc : |cp| ≤ 136 / 1000) (hd : ∑ j, |d j| ≤ 678)
    (τ : ℝ) (hτ : 25 ≤ τ) :
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + cp * P5 τ) + ∑ j, d j * Real.cos (τ * s j) := by p2m_exact_reverting @P2MW.S_RH_QiLift5_lift_tail5.solution

end

end RH.QiLift5
