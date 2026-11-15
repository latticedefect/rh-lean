-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.theorem_6_1_weil
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_theorem_6_1_weil
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- **Theorem 6.1 for the Weil matrix.** For `x > 1`, with `q = qWeil x` and `λ = λ*(x)`, the hypotheses `hq`
(`specialQ_qWeil`) and H1 (`H1_weil`) of `theorem_6_1` are discharged: under H2 (a gap `δ` above `λ*(x)` on
`ξ^⊥`), H3 (even unit trial vectors close to `ξ` with energy near `λ*(x)`), `ξ` even and square-summable, and `ftl2 ξ`
nonzero somewhere in the upper half-plane, every zero of `ftl2 ξ` is real. On the path: H2, H3 and `hU` for the Weil
matrix are what remains of `theorem_6_1` on this route. -/
@[blueprint "thm:rh-connesvsquad-theorem-6-1-weil"]
theorem theorem_6_1_weil {x : ℝ} (hx : 1 < x) (δ : ℝ) (hδ : 0 < δ) (ξ : ℤ → ℝ)
    (hξ : Summable fun k => ξ k ^ 2)
    (H2 : ∀ (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lamStar x + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : RH.ConnesVS.Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (RH.ConnesVS.extZ u k - ξ k) ^ 2 < ε ^ 2 ∧
        u ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ u < lamStar x + ε)
    (hev : ∀ k, ξ (-k) = ξ k) (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ RH.ConnesVS.ftl2 ξ z₁ ≠ 0) :
    ∀ z : ℂ, RH.ConnesVS.ftl2 ξ z = 0 → z.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_theorem_6_1_weil.solution

end

end RH.ConnesVSQuad
