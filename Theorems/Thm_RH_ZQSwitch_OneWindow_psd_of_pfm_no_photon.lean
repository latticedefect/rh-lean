-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.psd_of_pfm_no_photon
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_psd_of_pfm_no_photon
import Definitions.Def_RH_ZQSwitch_OneWindow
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

/-- Without a photon, photon-free positivity forces `A ⪰ 0`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the photon-energy classification of photon-free positivity: no photon allows no negative square. -/
@[blueprint "thm:rh-zqswitch-onewindow-psd-of-pfm-no-photon"]
theorem psd_of_pfm_no_photon [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ)
    (hno : ∀ x, A *ᵥ x ≠ c) (h : PFM A c) : PSD A := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_psd_of_pfm_no_photon.solution

end

end RH.ZQSwitch.OneWindow
