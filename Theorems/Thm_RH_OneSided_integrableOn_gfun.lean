-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean@94422a6c (lines 5-107; commit 94422a6c, the transform of a dilated reader) :: RH.OneSided.integrableOn_gfun
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean; laid out at the pin as module Plans.Nov15.DilationAverage = config preamble + lines 5-107 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_integrableOn_gfun
import Definitions.Def_DilationAverage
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
open scoped ArithmeticFunction

@[blueprint "thm:rh-onesided-integrableon-gfun"]
lemma integrableOn_gfun {s : ℂ} (hs : 3 < s.re) : IntegrableOn (gfun s) (Ioi 1) := by p2m_exact_reverting @P2MW.S_RH_OneSided_integrableOn_gfun.solution

end

end RH.OneSided
