-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.approx_step
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_approx_step
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- Under the lower bounds H1, H2 and approximability H3, there are truncation sizes N_n, shifts and simple even kernel generators whose transforms converge locally uniformly on {Im z ≠ 0} to `ftl2 ξ`. -/
@[blueprint "thm:rh-connesvs-approx-step"]
theorem approx_step {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε) :
    ∃ (N : ℕ → ℕ) (lamN : ℕ → ℝ) (ξN : ∀ n, Idx (N n) → ℝ),
      (∀ n, (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)).PosSemidef) ∧
      (∀ n, (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)) *ᵥ ξN n = 0) ∧
      (∀ n, ∀ v : Idx (N n) → ℝ,
        (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)) *ᵥ v = 0 →
          ∃ c : ℝ, v = c • ξN n) ∧
      (∀ n, ξN n ≠ 0) ∧ (∀ n i, ξN n i.neg = ξN n i) ∧
      TendstoLocallyUniformlyOn (fun n => trigFT (fun i : Idx (N n) => i.1) (ξN n)) (ftl2 ξ)
        atTop {z : ℂ | z.im ≠ 0} := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_approx_step.solution

end

end RH.ConnesVS
