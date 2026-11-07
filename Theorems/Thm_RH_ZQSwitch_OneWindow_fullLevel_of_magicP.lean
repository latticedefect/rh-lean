-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.fullLevel_of_magicP
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_fullLevel_of_magicP
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- A magic certificate with photon constant `c ≤ 2` gives whole-form positivity at level `x` (`x > 1`): `weilForm x g ≥ 0` for every level-`x` window `g`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — c ≤ 2 gives positivity of weilForm x on every level-x window, which on spans with negative photon energy is photon-free positivity with the energy margin R ≤ -1/2. -/
@[blueprint "thm:rh-zqswitch-onewindow-fulllevel-of-magicp"]
theorem fullLevel_of_magicP {x : ℝ} (hx : 1 < x) (C : RH.Hammer.WeilCohnElkies.WeilMagicP x) (hc : C.c ≤ 2)
    {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : 0 ≤ RH.Thesis.weilForm x g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_fullLevel_of_magicP.solution

end

end RH.ZQSwitch.OneWindow
