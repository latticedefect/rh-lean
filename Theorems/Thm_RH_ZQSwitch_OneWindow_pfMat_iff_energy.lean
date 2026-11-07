-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfMat_iff_energy
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfMat_iff_energy
import Definitions.Def_RH_ZQSwitch_OneWindow
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- The photon-energy classification for `PFMat` on the Weil Gram matrix: for windows `φ`, `PFMat x φ` holds exactly when `A₀ = gram x φ` has at most one negative square if the pole vector is nonzero with a photon of energy `≤ 0`, and `A₀ ⪰ 0` otherwise. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the photon-energy classification of photon-free positivity: the classification for the Weil Gram matrix of a span. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfmat-iff-energy"]
theorem pfMat_iff_energy [DecidableEq ι] {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ) :
    RH.ConnectWeil.PFMat x φ ↔
      (NonposPhoton (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) → NNP (RH.ConnectWeil.gram x φ)) ∧
      (¬ NonposPhoton (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) → PSD (RH.ConnectWeil.gram x φ)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfMat_iff_energy.solution

end

end RH.ZQSwitch.OneWindow
