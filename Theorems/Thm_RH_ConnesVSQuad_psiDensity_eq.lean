-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.psiDensity_eq
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_psiDensity_eq
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

@[blueprint "thm:rh-connesvsquad-psidensity-eq"]
lemma psiDensity_eq (L : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    psiDensity L D x = ∫ y in (0:ℝ)..L, psiDirac L y x * D y := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_psiDensity_eq.solution

end

end RH.ConnesVSQuad
