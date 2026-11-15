-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.qForm_qArch
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_qForm_qArch
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The quadratic form of the archimedean pairing: `Σ_{i,j} v_i v_j q_{ij} = archPair L Φ`. -/
@[blueprint "thm:rh-connesvsquad-qform-qarch"]
theorem qForm_qArch {L : ℝ} (hL : 0 < L) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    qForm (qArch L) v = archPair L (phiV L v) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_qForm_qArch.solution

end

end RH.ConnesVSQuad
