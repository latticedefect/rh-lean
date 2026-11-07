-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.photon_step
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_photon_step
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **Photon update.** For `s ≠ 0`, the shifted vector `(x₀ - (δ/s) w, δ/s)` is the photon of the enlarged span, and its energy is `R' = R + δ²/s`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the photon of the enlarged span and its energy, for the next step. -/
@[blueprint "thm:rh-zqswitch-onewindow-photon-step"]
theorem photon_step (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (x₀ : ι → ℝ) (hx : (G.submatrix some some) *ᵥ x₀ = fun i => c (some i))
    (hs : G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w) ≠ 0) :
    G *ᵥ shiftVec x₀ w ((c none - (fun i => c (some i)) ⬝ᵥ w) / (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w))) = c ∧
    c ⬝ᵥ shiftVec x₀ w ((c none - (fun i => c (some i)) ⬝ᵥ w) / (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)))
      = (fun i => c (some i)) ⬝ᵥ x₀ + (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 /
          (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_photon_step.solution

end

end RH.ZQSwitch.OneWindow
