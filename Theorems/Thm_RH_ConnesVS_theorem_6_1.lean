-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.theorem_6_1
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_theorem_6_1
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

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- Under the special-form kernel `q` and the bounds H1, H2, H3 on its truncations, for an even square-summable ξ with `ftl2 ξ` nonzero at some point of the upper half-plane, every zero of the Fourier transform `ftl2 ξ` is real. -/
@[blueprint "thm:rh-connesvs-theorem-6-1"]
theorem theorem_6_1 {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε)
    (hev : ∀ k, ξ (-k) = ξ k) (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ ftl2 ξ z₁ ≠ 0) :
    ∀ z : ℂ, ftl2 ξ z = 0 → z.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_theorem_6_1.solution

end

end RH.ConnesVS
