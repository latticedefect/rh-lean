-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfm_iff_energy
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfm_iff_energy
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **The photon-energy classification.** For symmetric `A`: photon-free positivity on `c^⊥` is exactly "at most one negative square" when `c ≠ 0` has a photon of energy `≤ 0`, and exactly `A ⪰ 0` otherwise (positive energy, no photon, or `c = 0`). The photon energy decides whether the one negative square is allowed. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the photon-energy classification of photon-free positivity: the classification for a symmetric matrix. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfm-iff-energy"]
theorem pfm_iff_energy [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ) :
    PFM A c ↔ (NonposPhoton A c → NNP A) ∧ (¬ NonposPhoton A c → PSD A) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfm_iff_energy.solution

end

end RH.ZQSwitch.OneWindow
