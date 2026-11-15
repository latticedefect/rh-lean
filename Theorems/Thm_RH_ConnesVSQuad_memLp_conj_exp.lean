-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.memLp_conj_exp
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_memLp_conj_exp
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open MeasureTheory AddCircle

/-- The weight `t ↦ conj (e^{-izt})` is square-integrable on `(0, 1]`. -/
@[blueprint "thm:rh-connesvsquad-memlp-conj-exp"]
lemma memLp_conj_exp (z : ℂ) :
    MemLp (fun t : ℝ => starRingEnd ℂ (Complex.exp (-(I * z * t)))) 2
      (volume.restrict (Set.Ioc (0:ℝ) (0 + 1))) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_memLp_conj_exp.solution

end

end RH.ConnesVSQuad
