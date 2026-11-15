-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.integrableOn_sq_KQ
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFour_integrableOn_sq_KQ
import Definitions.Def_U63_LevelFour
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `ĝ² K` is integrable on `τ > 0` for a level-4 window. -/
@[blueprint "thm:rh-qilevelfour-integrableon-sq-kq"]
theorem integrableOn_sq_KQ {g : ℝ → ℝ} (hg : IsWindow 4 g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * KQ τ) (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_QiLevelFour_integrableOn_sq_KQ.solution

end

end RH.QiLevelFour
