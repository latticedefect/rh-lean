-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.nearTerm_ge_surface
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_nearTerm_ge_surface
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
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

/-- **The surface of each near Lévy term**: `nearTerm (log x) g k ≥ (farTerm ((log x)/2) k − farTerm (log x) k) · ‖g‖²` on a
level-`x` window. Pairing each jump `u ≤ (log x)/2` with its reflection `log x − u` (`autocorr_reflect`), and using that the
weight `2e^{−(2k+½)u}` is larger at the shorter jump, the near jumps cost at least the weight of `[(log x)/2, log x]`. -/
@[blueprint "thm:rh-zqswitch-magicmap-nearterm-ge-surface"]
theorem nearTerm_ge_surface {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (k : ℕ) :
    (farTerm (Real.log x / 2) k - farTerm (Real.log x) k) * (∫ w, g w ^ 2) ≤ nearTerm (Real.log x) g k := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_nearTerm_ge_surface.solution

end

end RH.ZQSwitch.MagicMap
