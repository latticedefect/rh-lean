-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfMat_photon_step
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfMat_photon_step
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- For Schur complement `s ≠ 0`, with Galerkin representer `w` and old photon `x₀` of energy `R`, the photon of the enlarged Weil span exists and has energy `R + δ²/s`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the photon of the enlarged span and its energy, for the next step. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfmat-photon-step"]
theorem pfMat_photon_step {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ)
    (w : ι → ℝ) (hw : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w = fun i => RH.ConnectWeil.gram x ψ (some i) none)
    (x₀ : ι → ℝ) (hx : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ x₀ = RH.ConnectWeil.poleVec (fun i => ψ (some i)))
    (hs : RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w) ≠ 0) :
    ∃ x₁ : Option ι → ℝ, RH.ConnectWeil.gram x ψ *ᵥ x₁ = RH.ConnectWeil.poleVec ψ ∧
      RH.ConnectWeil.poleVec ψ ⬝ᵥ x₁ = RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ x₀ +
        (RH.Thesis.poleMoment (ψ none) - RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ w) ^ 2 /
          (RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfMat_photon_step.solution

end

end RH.ZQSwitch.OneWindow
