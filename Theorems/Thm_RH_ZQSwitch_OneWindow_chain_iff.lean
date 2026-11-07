-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.chain_iff
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_chain_iff
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **Window by window.** For any predicate `P` and reals `R` on stages (read: photon-free positivity and the photon energy after `N` added windows): if each step satisfies the energy criterion while the energy is negative (`R N < 0 → (P (N + 1) ↔ P N ∧ R (N + 1) ≤ 0)`) and the energy never decreases, then `P N ↔ P 0` as long as `R N < 0`: positivity propagates for free while the photon energy stays below 0. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: photon-free positivity propagates window by window while the photon energy stays negative. -/
@[blueprint "thm:rh-zqswitch-onewindow-chain-iff"]
theorem chain_iff (P : ℕ → Prop) (R : ℕ → ℝ) (hstep : ∀ N, R N < 0 → (P (N + 1) ↔ P N ∧ R (N + 1) ≤ 0))
    (hmono : ∀ N, R N ≤ R (N + 1)) : ∀ N, R N < 0 → (P N ↔ P 0) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_chain_iff.solution

end

end RH.ZQSwitch.OneWindow
