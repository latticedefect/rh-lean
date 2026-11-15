-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.riemannHypothesis_of_poincare
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_riemannHypothesis_of_poincare
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **RH from one Poincaré inequality per rung.** If for every `n ≥ 2` every photon-free level-`(n+1)` window has near and prime
jump energy at least `−rungMass n · ‖g‖²`, Mathlib's `RiemannHypothesis` holds (through `riemannHypothesis_of_widen_core`). -/
@[blueprint "thm:rh-zqswitch-magicmap-riemannhypothesis-of-poincare"]
theorem riemannHypothesis_of_poincare
    (H : ∀ n : ℕ, 2 ≤ n → ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      -rungMass n * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_riemannHypothesis_of_poincare.solution

end

end RH.ZQSwitch.MagicMap
