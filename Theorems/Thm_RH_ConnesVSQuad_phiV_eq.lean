-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.phiV_eq
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_phiV_eq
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

/-- `Φ(y) = Re((f* ∗ f)(y) + (f* ∗ f)(−y))` for `y ≥ 0`, with `f = Σ_k v_k U_k`. -/
@[blueprint "thm:rh-connesvsquad-phiv-eq"]
theorem phiV_eq {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    phiV L v y = (convStar (fV L v) (fV L v) y + convStar (fV L v) (fV L v) (-y)).re := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_phiV_eq.solution

end

end RH.ConnesVSQuad
