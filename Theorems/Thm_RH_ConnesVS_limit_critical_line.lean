-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.limit_critical_line
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_limit_critical_line
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

/-- If each trigFT of ξ_n has only real zeros and the transforms, composed with s ↦ I(s - 1/2), converge locally uniformly on `Re s > 1/2` to f composed with it, and f(I(2 - 1/2)) ≠ 0, then f(I(s-1/2)) ≠ 0 for all s with `Re s > 1/2`. -/
@[blueprint "thm:rh-connesvs-limit-critical-line"]
theorem limit_critical_line (N : ℕ → ℕ) (ξ : ∀ n, Idx (N n) → ℝ)
    (hreal : ∀ n z, trigFT (fun i : Idx (N n) => i.1) (ξ n) z = 0 → z.im = 0)
    (f : ℂ → ℂ)
    (hconv : TendstoLocallyUniformlyOn
      (fun n s => trigFT (fun i : Idx (N n) => i.1) (ξ n) (Complex.I * (s - 1 / 2)))
      (fun s => f (Complex.I * (s - 1 / 2))) atTop {s : ℂ | 1 / 2 < s.re})
    (h2 : f (Complex.I * (2 - 1 / 2)) ≠ 0) :
    ∀ s : ℂ, 1 / 2 < s.re → f (Complex.I * (s - 1 / 2)) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_limit_critical_line.solution

end

end RH.ConnesVS
