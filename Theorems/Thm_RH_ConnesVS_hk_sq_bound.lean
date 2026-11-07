-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.hk_sq_bound
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_hk_sq_bound
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- For `0 < y₀ ≤ abs z.im` and `‖z‖ ≤ R`, `‖hk z k‖^2` is at most an explicit constant (depending on y₀, R) times `1/(1+k^2)`. -/
@[blueprint "thm:rh-connesvs-hk-sq-bound"]
theorem hk_sq_bound (y₀ R : ℝ) (hy : 0 < y₀) (z : ℂ) (hz1 : y₀ ≤ |z.im|) (hz2 : ‖z‖ ≤ R) (k : ℤ) :
    ‖hk z k‖ ^ 2 ≤ ((Real.exp R + 1) ^ 2 * (1 / y₀ ^ 2 + 1 / (2 * Real.pi ^ 2) +
        R ^ 2 / (2 * Real.pi ^ 2 * y₀ ^ 2))) * (1 / (1 + (k : ℝ) ^ 2)) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_hk_sq_bound.solution

end

end RH.ConnesVS
