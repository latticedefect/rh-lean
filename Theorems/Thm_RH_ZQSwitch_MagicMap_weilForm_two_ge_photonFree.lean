-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.weilForm_two_ge_photonFree
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_weilForm_two_ge_photonFree
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **Rung 2 on photon-free windows, bulk from the photon**: `weilForm 2 g ≥ photonFreeMass2 · ‖g‖²` on every photon-free
level-`3` window. -/
@[blueprint "thm:rh-zqswitch-magicmap-weilform-two-ge-photonfree"]
theorem weilForm_two_ge_photonFree {g : ℝ → ℝ} (hg : IsWindow (((2 : ℕ) : ℝ) + 1) g) (hM : poleMoment g = 0) :
    photonFreeMass2 * (∫ w, g w ^ 2) ≤ weilForm ((2 : ℕ) : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_weilForm_two_ge_photonFree.solution

end

end RH.ZQSwitch.MagicMap
