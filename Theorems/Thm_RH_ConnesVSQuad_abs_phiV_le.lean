-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.abs_phiV_le
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_abs_phiV_le
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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

/-- `|Φ(y)| ≤ Φ(0)` for `y ≥ 0`: `|(f* ∗ f)(±y)| ≤ ∫ |f|² = (f* ∗ f)(0)` by `|ab| ≤ (|a|² + |b|²)/2` and translation
invariance. This is the positivity that bounds each part of the Weil pairing of `Φ` by a multiple of `v·v`. -/
@[blueprint "thm:rh-connesvsquad-abs-phiv-le"]
theorem abs_phiV_le {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    |phiV L v y| ≤ phiV L v 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_abs_phiV_le.solution

end

end RH.ConnesVSQuad
