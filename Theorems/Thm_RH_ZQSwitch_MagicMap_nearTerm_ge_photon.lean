-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.nearTerm_ge_photon
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_nearTerm_ge_photon
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **The photon bound on each near Lévy term**: on a photon-free level-`x` window,
`nearTerm (log x) g k ≥ (2e^{−(2k+½) log x}/cosh((log x)/2)) · 2 sinh((log x)/2) · ‖g‖²`. The weight `2e^{−(2k+½)u}` is at least
`(2e^{−(2k+½)L}/cosh(L/2)) cosh(u/2)` on `[0, L]`, and the cosh-average of the jump costs is fixed (`photonFree_jump_identity`). -/
@[blueprint "thm:rh-zqswitch-magicmap-nearterm-ge-photon"]
theorem nearTerm_ge_photon {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) (k : ℕ) :
    2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * Real.log x) / Real.cosh (Real.log x / 2)
        * (2 * Real.sinh (Real.log x / 2) * ∫ w, g w ^ 2) ≤ nearTerm (Real.log x) g k := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_nearTerm_ge_photon.solution

end

end RH.ZQSwitch.MagicMap
