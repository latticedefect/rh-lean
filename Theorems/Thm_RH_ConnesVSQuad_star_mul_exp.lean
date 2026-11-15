-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.star_mul_exp
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_star_mul_exp
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

@[blueprint "thm:rh-connesvsquad-star-mul-exp"]
lemma star_mul_exp {L : ℝ} (hL : 0 < L) (m n : ℤ) (x y : ℝ) :
    star (((L ^ (-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * ((x - y : ℝ) : ℂ) / L)) *
      (((L ^ (-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * x / L)) =
    ((1 / L : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * (y - x) / L + 2 * π * Complex.I * n * x / L) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_star_mul_exp.solution

end

end RH.ConnesVSQuad
