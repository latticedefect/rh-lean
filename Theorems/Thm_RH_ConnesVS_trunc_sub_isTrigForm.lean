-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.trunc_sub_isTrigForm
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_trunc_sub_isTrigForm
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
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

/-- If `SpecialQ q a b` then `IsTrigForm N (trunc q N - lam • 1) (fun i => a i.1 - lam) (fun i => b i.1)`. -/
@[blueprint "thm:rh-connesvs-trunc-sub-istrigform"]
theorem trunc_sub_isTrigForm {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (N : ℕ) (lam : ℝ) :
    IsTrigForm N (trunc q N - lam • (1 : Matrix (Idx N) (Idx N) ℝ))
      (fun i => a i.1 - lam) (fun i => b i.1) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_trunc_sub_isTrigForm.solution

end

end RH.ConnesVS
