-- GENERATED statement from intake/raw/plans_2026-11-10/wire_golden/WireGolden.lean@d5336cf4 (whole file; commit d5336cf4, the doors of the magic map and the fold step) :: RH.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three
-- (intake copy intake/raw/plans_2026-11-10/wire_golden/WireGolden.lean; laid out at the pin as module Plans.Nov10.WireGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_Wire_riemannHypothesis_of_poincare_ge_three
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_Transfer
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.ZQSwitch.MagicMap.Wire

section
open RH.Thesis RH.Thesis.LevyEnergy RH.ZQSwitch.MagicMap

/-- Mathlib's `RiemannHypothesis` follows if, for every natural number `n ≥ 3` with photon-free positivity at level `n`
(`PFLevel n`), every window `g` of level `n + 1` with zero pole moment has near archimedean jump energy at the length
`log (n + 1)` plus prime jump energy at level `n` at least `−rungMass n · ∫ g²`. Proof path: riemannHypothesis_of_widen_core
(the widening step at every `n ≥ 2` gives RH) — this hypothesis is the widening step for `n ≥ 3` in Poincaré form, by
widen_core_iff_poincare, and the case `n = 2` is widen_core_two, so what is left is the step for `n ≥ 3`. -/
@[blueprint "thm:rh-zqswitch-magicmap-wire-riemannhypothesis-of-poincare-ge-three"]
theorem riemannHypothesis_of_poincare_ge_three
    (H : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      -rungMass n * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_Wire_riemannHypothesis_of_poincare_ge_three.solution

end

end RH.ZQSwitch.MagicMap.Wire
