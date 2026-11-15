-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.H1_weil
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_H1_weil
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- **H1 for the Weil matrix at the bottom of the spectrum.** For `x > 1`, every truncation of `qWeil x` satisfies
`λ*(x) v·v ≤ v·Q_N v` with `λ*(x)` the infimum of the Rayleigh quotients. This is H1 of `theorem_6_1` at the
`λ` to which H2 and H3 refer. -/
@[blueprint "thm:rh-connesvsquad-h1-weil"]
theorem H1_weil {x : ℝ} (hx : 1 < x) :
    ∀ (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ),
      lamStar x * (v ⬝ᵥ v) ≤ v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_H1_weil.solution

end

end RH.ConnesVSQuad
