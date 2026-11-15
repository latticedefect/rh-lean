-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.poincare_of_rungMagic
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_poincare_of_rungMagic
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_ZQSwitch_RungMagic
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **A rung certificate is a Poincaré certificate.** A `RungMagic n` (`n ≥ 2`) gives, on every photon-free level-`(n+1)` window,
near and prime jump energy at least `−rungMass n · ‖g‖²`. -/
@[blueprint "thm:rh-zqswitch-magicmap-poincare-of-rungmagic"]
theorem poincare_of_rungMagic {n : ℕ} (hn : 2 ≤ n) (C : RH.ZQSwitch.Rung.RungMagic n) :
    ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      -rungMass n * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_poincare_of_rungMagic.solution

end

end RH.ZQSwitch.MagicMap
