-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.widen_core_of_bddBelow
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_widen_core_of_bddBelow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **The rung from a lower bound.** For `n ≥ 1`: if `weilForm n` is bounded below, by any constant, on the level-`(n+1)` windows with pole moment 1, then `weilForm n g ≥ 0` on every level-`(n+1)` window `g` with pole moment 0, the conclusion of `widen_core` at `n`, without using photon-free positivity at level `n`. Proof path: riemannHypothesis_of_widen_core (through widen_core) — a lower bound of weilForm n on the level-(n+1) windows with pole moment 1 supplies widen_core at n. -/
@[blueprint "thm:rh-zqswitch-onewindow-widen-core-of-bddbelow"]
theorem widen_core_of_bddBelow {n : ℕ}
    (hbdd : ∃ m : ℝ, ∀ g, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 1 →
      m ≤ RH.Thesis.weilForm (n : ℝ) g) (hn : 1 ≤ n) :
    ∀ g, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_widen_core_of_bddBelow.solution

end

end RH.ZQSwitch.OneWindow
