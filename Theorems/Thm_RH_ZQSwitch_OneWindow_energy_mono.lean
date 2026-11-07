-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.energy_mono
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_energy_mono
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- For `s > 0` and any `x₀`, with `R = c'·x₀`: `R ≤ R + δ²/s`. When `x₀` is the old photon, `R` is the photon energy and it can only grow when a window is added. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the photon energy does not decrease along added windows with s > 0. -/
@[blueprint "thm:rh-zqswitch-onewindow-energy-mono"]
theorem energy_mono (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ) (w : ι → ℝ)
    (hs : 0 < G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) (x₀ : ι → ℝ) :
    (fun i => c (some i)) ⬝ᵥ x₀ ≤ (fun i => c (some i)) ⬝ᵥ x₀ + (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 /
        (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_energy_mono.solution

end

end RH.ZQSwitch.OneWindow
