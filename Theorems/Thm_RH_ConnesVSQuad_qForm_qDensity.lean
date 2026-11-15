-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.qForm_qDensity
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_qForm_qDensity
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The quadratic form of a density: `Σ_{i,j} v_i v_j q_{ij} = ∫₀ᴸ D(y) Φ(y) dy`. -/
@[blueprint "thm:rh-connesvsquad-qform-qdensity"]
theorem qForm_qDensity {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 L) {N : ℕ}
    (v : RH.ConnesVS.Idx N → ℝ) :
    qForm (qDensity L D) v = ∫ y in (0:ℝ)..L, D y * phiV L v y := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_qForm_qDensity.solution

end

end RH.ConnesVSQuad
