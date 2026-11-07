-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.ground_state_step
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_ground_state_step
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- Given a special-form kernel with lower bounds H1, H2 and a symmetric unit trial vector u of energy below lam+ε, the truncation at N has a simple even ground state f with ‖f-u‖² < 2ε/δ. -/
@[blueprint "thm:rh-connesvs-ground-state-step"]
theorem ground_state_step {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ)
    (hδ : 0 < δ) (ξ : ℤ → ℝ)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) (hεδ : ε ≤ δ) (u : Idx N → ℝ) (hue : ∀ i, u i.neg = u i)
    (hu1 : u ⬝ᵥ u = 1) (huA : u ⬝ᵥ trunc q N *ᵥ u < lam + ε) :
    ∃ (lam' : ℝ) (f : Idx N → ℝ),
      (trunc q N - lam' • (1 : Matrix (Idx N) (Idx N) ℝ)).PosSemidef ∧
      (trunc q N - lam' • (1 : Matrix (Idx N) (Idx N) ℝ)) *ᵥ f = 0 ∧
      (∀ v : Idx N → ℝ, (trunc q N - lam' • (1 : Matrix (Idx N) (Idx N) ℝ)) *ᵥ v = 0 →
        ∃ c : ℝ, v = c • f) ∧
      f ≠ 0 ∧ (∀ i, f i.neg = f i) ∧ (f - u) ⬝ᵥ (f - u) < 2 * ε / δ := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_ground_state_step.solution

end

end RH.ConnesVS
