-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.exp_arg
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_exp_arg
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

@[blueprint "thm:rh-connesvsquad-exp-arg"]
lemma exp_arg (L y : ℝ) (n : ℤ) :
    Complex.exp (2 * π * Complex.I * n * y / L) =
      (Real.cos (2 * π * n * y / L) : ℂ) + (Real.sin (2 * π * n * y / L) : ℂ) * Complex.I := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_exp_arg.solution

end

end RH.ConnesVSQuad
