-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.lamWeil_le_lamStar
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_lamWeil_le_lamStar
import Definitions.Def_U63_ConnesQuadProp41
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

/-- `λ₀(x) ≤ λ*(x)`: the set of Rayleigh quotients is nonempty and bounded below by `λ₀(x)`. -/
@[blueprint "thm:rh-connesvsquad-lamweil-le-lamstar"]
theorem lamWeil_le_lamStar {x : ℝ} (hx : 1 < x) : lamWeil x ≤ lamStar x := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_lamWeil_le_lamStar.solution

end

end RH.ConnesVSQuad
