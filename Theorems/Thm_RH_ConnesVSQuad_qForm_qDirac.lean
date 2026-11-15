-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.qForm_qDirac
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_qForm_qDirac
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The quadratic form of a Dirac combination: `Σ_{i,j} v_i v_j q_{ij} = Σ_k w_k Φ(y_k)`. -/
@[blueprint "thm:rh-connesvsquad-qform-qdirac"]
theorem qForm_qDirac {ι : Type*} (L : ℝ) (s : Finset ι) (w y : ι → ℝ) {N : ℕ}
    (v : RH.ConnesVS.Idx N → ℝ) :
    qForm (qDirac L s w y) v = ∑ k ∈ s, w k * phiV L v (y k) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_qForm_qDirac.solution

end

end RH.ConnesVSQuad
