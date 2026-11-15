-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.hasDerivAt_psiDensity
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_hasDerivAt_psiDensity
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- Differentiation under the integral sign: `ψ'(x) = 2 ∫₀^L (1 − y/L) cos(2πx(1 − y/L)) D(y) dy` for an
integrable density `D`. This identifies the diagonal `a n = ψ'(n)` of `SpecialQ` with the integral of `(9)`. -/
@[blueprint "thm:rh-connesvsquad-hasderivat-psidensity"]
theorem hasDerivAt_psiDensity {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 L)
    (x : ℝ) :
    HasDerivAt (psiDensity L D)
      (∫ y in (0:ℝ)..L, 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L)) * D y) x := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_hasDerivAt_psiDensity.solution

end

end RH.ConnesVSQuad
