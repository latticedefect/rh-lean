-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfMat_of_energy_dilation
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfMat_of_energy_dilation
import Definitions.Def_RH_ZQSwitch_OneWindow
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **`widen_core` along the flip path, by photon energy.** For `n ≥ 1` and a family of level-`(n+1)` windows whose undilated path from level 2 is continuous, photon-free positivity of `weilForm n` on the family (`PFMat n φ`) follows when, at every support `t ∈ [2, n+1]`, the path pole vector is nonzero, the path Gram matrix is nonsingular and the path photon has nonzero energy. Proof path: riemannHypothesis_of_widen_core (through widen_core), along the dilation path of RH.Flips from the level-2 base photonFree_le_two — photon-free positivity of the widen_core spans at the end of the path, with nondegeneracy read as nonvanishing photon energy. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfmat-of-energy-dilation"]
theorem pfMat_of_energy_dilation {n : ℕ} (hn : 1 ≤ n) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, RH.Thesis.IsWindow ((n : ℝ) + 1) (φ i))
    (hcont : RH.Flips.DilationContinuous (RH.Flips.undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1))
    (hE : EnergyAlong (RH.Flips.undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1)) : RH.ConnectWeil.PFMat (n : ℝ) φ := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfMat_of_energy_dilation.solution

end

end RH.ZQSwitch.OneWindow
