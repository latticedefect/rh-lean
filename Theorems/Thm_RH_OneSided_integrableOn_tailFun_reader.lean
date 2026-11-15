-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean@9b8df538 (lines 7-300; commit 9b8df538, the sharp reader and its Mellin relation) :: RH.OneSided.integrableOn_tailFun_reader
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean; laid out at the pin as module Plans.Nov15.RieszReader = config preamble + lines 7-300 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_integrableOn_tailFun_reader
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RieszReader
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- The reader's Mellin integral converges at `s = 3`. -/
@[blueprint "thm:rh-onesided-integrableon-tailfun-reader"]
lemma integrableOn_tailFun_reader (k : ℕ) : IntegrableOn (tailFun (reader k) ((3 : ℝ) : ℂ)) (Ioi 1) := by p2m_exact_reverting @P2MW.S_RH_OneSided_integrableOn_tailFun_reader.solution

end

end RH.OneSided
