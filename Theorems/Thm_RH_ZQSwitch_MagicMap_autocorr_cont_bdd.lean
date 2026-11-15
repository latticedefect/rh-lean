-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.autocorr_cont_bdd
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_autocorr_cont_bdd
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis
open scoped ArithmeticFunction

/-- On a window, `u ↦ A_g(u)` is continuous and `|A_g(u)| ≤ ‖g‖²`. Used to integrate the Lévy terms piece by piece. -/
@[blueprint "thm:rh-zqswitch-magicmap-autocorr-cont-bdd"]
theorem autocorr_cont_bdd {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Continuous (autocorr g) ∧ ∀ u, |autocorr g u| ≤ ∫ w, g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_autocorr_cont_bdd.solution

end

end RH.ZQSwitch.MagicMap
