-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.rung_two_of_energy
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_rung_two_of_energy
import Definitions.Def_RH_ZQSwitch_OneWindow
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **The `n = 2` rung.** For level-3 windows with a continuous undilated path, photon-free positivity of `weilForm 2` on the family (`PFMat 2 φ`) follows when the path pole vector, the path photon energy and the path Gram determinant do not vanish for `t ∈ [2, 3]`, the stretch over which the prime 2 enters. Proof path: riemannHypothesis_of_widen_core (through widen_core), along the dilation path of RH.Flips from the level-2 base photonFree_le_two — the n = 2 rung of widen_core, on the stretch t ∈ [2, 3]. -/
@[blueprint "thm:rh-zqswitch-onewindow-rung-two-of-energy"]
theorem rung_two_of_energy {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow 3 (φ i))
    (hcont : RH.Flips.DilationContinuous (RH.Flips.undilate 3 φ) 3)
    (hE : EnergyAlong (RH.Flips.undilate 3 φ) 3) : RH.ConnectWeil.PFMat 2 φ := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_rung_two_of_energy.solution

end

end RH.ZQSwitch.OneWindow
