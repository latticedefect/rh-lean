-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.theorem_6_1'
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_theorem_6_1'
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open RH.ConnesVS
open Finset Matrix

/-- Theorem 6.1 of Connes–van Suijlekom for the series transform `ftl2`, with `theorem_6_1`'s
hypothesis `hU` replaced by `ξ ≠ 0`: under the special-form kernel `q` and the bounds H1, H2, H3
on its truncations, for a nonzero even square-summable `ξ`, every zero of `ftl2 ξ` is real. -/
@[blueprint "thm:rh-connesvsquad-theorem-6-1"]
theorem theorem_6_1' {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε)
    (hev : ∀ k, ξ (-k) = ξ k) (h0 : ξ ≠ 0) :
    ∀ z : ℂ, ftl2 ξ z = 0 → z.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_theorem_6_1'.solution

end

end RH.ConnesVSQuad
