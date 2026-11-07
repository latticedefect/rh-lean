-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.chain_crossing
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_chain_crossing
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- For any predicate `P` and reals `R` on stages (read: photon-free positivity and the photon energy along an ordering of windows), with the energy criterion at each step where `R N < 0` and `P (N + 1) → P N`: if the energy crosses from negative to positive at step `N → N + 1`, `P` (photon-free positivity) fails at every later stage `M ≥ N + 1`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: photon-free positivity is lost from the step where the photon energy crosses from negative to positive. -/
@[blueprint "thm:rh-zqswitch-onewindow-chain-crossing"]
theorem chain_crossing (P : ℕ → Prop) (R : ℕ → ℝ) (hstep : ∀ N, R N < 0 → (P (N + 1) ↔ P N ∧ R (N + 1) ≤ 0))
    (hrestrict : ∀ N, P (N + 1) → P N) (N : ℕ) (hN : R N < 0) (hN1 : 0 < R (N + 1)) :
    ∀ M, N + 1 ≤ M → ¬ P M := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_chain_crossing.solution

end

end RH.ZQSwitch.OneWindow
