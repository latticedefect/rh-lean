-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.hasDerivAt_psiFP
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_hasDerivAt_psiFP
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

/-- Differentiation under the integral sign for the finite part:
`ψ'(x) = ∫₀ᴸ w(y)(2 cos(2πx) − 2(1 − y/L) cos(2πx(1 − y/L))) dy` when `y ↦ y w(y)` is integrable on `[0, L]`.
This identifies the diagonal `a n = ψ'(n)` of `SpecialQ` for `FP_w` with the integral of `(9)`. -/
@[blueprint "thm:rh-connesvsquad-hasderivat-psifp"]
theorem hasDerivAt_psiFP {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) (x₀ : ℝ) :
    HasDerivAt (psiFP L w)
      (∫ y in (0:ℝ)..L, w y * (2 * Real.cos (2 * π * x₀) -
        2 * (1 - y / L) * Real.cos (2 * π * x₀ * (1 - y / L)))) x₀ := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_hasDerivAt_psiFP.solution

end

end RH.ConnesVSQuad
