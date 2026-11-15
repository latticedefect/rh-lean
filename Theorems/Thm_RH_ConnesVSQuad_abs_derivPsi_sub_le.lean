-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.abs_derivPsi_sub_le
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_abs_derivPsi_sub_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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

@[blueprint "thm:rh-connesvsquad-abs-derivpsi-sub-le"]
lemma abs_derivPsi_sub_le {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (x : ℝ) :
    |2 * Real.cos (2 * π * x) - 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L))|
      ≤ 2 * (2 * π * |x| + 1) / L * y := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_abs_derivPsi_sub_le.solution

end

end RH.ConnesVSQuad
