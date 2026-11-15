-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: LevelFive) :: RH.QiLevelFive.integrableOn_sq_KQ5
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean; laid out at the pin as module Plans.Nov12.LevelFive = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFive_integrableOn_sq_KQ5
import Definitions.Def_U63_LevelFive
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

namespace RH.QiLevelFive

noncomputable section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `ĝ² K₅` is integrable on `τ > 0` for a level-5 window. -/
@[blueprint "thm:rh-qilevelfive-integrableon-sq-kq5"]
theorem integrableOn_sq_KQ5 {g : ℝ → ℝ} (hg : IsWindow 5 g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * KQ5 τ) (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_QiLevelFive_integrableOn_sq_KQ5.solution

end

end RH.QiLevelFive
