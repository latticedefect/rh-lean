-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.widenCore_iff_energy
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_widenCore_iff_energy
import Definitions.Def_RH_ZQSwitch_OneWindow
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **`widen_core` by photon energy.** `widen_core` at `n` holds exactly when, for every finite family of level-`(n+1)` windows, the Gram matrix `A₀` of `weilForm n` has at most one negative square if the pole vector is nonzero with a photon of energy `≤ 0`, and `A₀ ⪰ 0` otherwise. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the photon-energy classification of photon-free positivity: widen_core at n as the classification on every finite family of level-(n+1) windows. -/
@[blueprint "thm:rh-zqswitch-onewindow-widencore-iff-energy"]
theorem widenCore_iff_energy (n : ℕ) :
    RH.ConnectWeil.WidenCore n ↔ ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ i, RH.Thesis.IsWindow ((n : ℝ) + 1) (φ i)) →
      (NonposPhoton (RH.ConnectWeil.gram (n : ℝ) φ) (RH.ConnectWeil.poleVec φ) → NNP (RH.ConnectWeil.gram (n : ℝ) φ)) ∧
      (¬ NonposPhoton (RH.ConnectWeil.gram (n : ℝ) φ) (RH.ConnectWeil.poleVec φ) → PSD (RH.ConnectWeil.gram (n : ℝ) φ)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_widenCore_iff_energy.solution

end

end RH.ZQSwitch.OneWindow
