-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.quad_photon
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_quad_photon
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- With a photon `x₀` of the span (`A x₀ = c`, `R = c·x₀ ≠ 0`), every `u` splits `A`-orthogonally into a photon-free part and a multiple of `x₀`: `uᵀAu = kᵀAk + (c·u)²/R`, `k = u - ((c·u)/R) x₀`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the photon splitting behind the threshold of the one-window test. -/
@[blueprint "thm:rh-zqswitch-onewindow-quad-photon"]
theorem quad_photon {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ ≠ 0) (u : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ u) = (u - ((c ⬝ᵥ u) / (c ⬝ᵥ x₀)) • x₀) ⬝ᵥ (A *ᵥ (u - ((c ⬝ᵥ u) / (c ⬝ᵥ x₀)) • x₀))
      + (c ⬝ᵥ u) ^ 2 / (c ⬝ᵥ x₀) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_quad_photon.solution

end

end RH.ZQSwitch.OneWindow
