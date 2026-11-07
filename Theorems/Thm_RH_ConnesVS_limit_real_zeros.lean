-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.limit_real_zeros
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_limit_real_zeros
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- If each Fourier transform `trigFT` of ξ_n has only real zeros, the transforms converge locally uniformly on both open half-planes to f, and f is nonzero somewhere in each half-plane, then every zero of f is real. -/
@[blueprint "thm:rh-connesvs-limit-real-zeros"]
theorem limit_real_zeros (N : ℕ → ℕ) (ξ : ∀ n, Idx (N n) → ℝ)
    (hreal : ∀ n z, trigFT (fun i : Idx (N n) => i.1) (ξ n) z = 0 → z.im = 0)
    (f : ℂ → ℂ)
    (hconvU : TendstoLocallyUniformlyOn (fun n => trigFT (fun i : Idx (N n) => i.1) (ξ n)) f atTop
      {z : ℂ | 0 < z.im})
    (hconvL : TendstoLocallyUniformlyOn (fun n => trigFT (fun i : Idx (N n) => i.1) (ξ n)) f atTop
      {z : ℂ | z.im < 0})
    (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ f z₁ ≠ 0) (hL : ∃ z₁ : ℂ, z₁.im < 0 ∧ f z₁ ≠ 0) :
    ∀ z : ℂ, f z = 0 → z.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_limit_real_zeros.solution

end

end RH.ConnesVS
