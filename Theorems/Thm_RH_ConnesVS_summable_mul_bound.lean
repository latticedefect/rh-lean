-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.summable_mul_bound
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_summable_mul_bound
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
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

/-- If `‖h k‖^2 ≤ B/(1+k^2)` and `d` is square-summable, then `∑ d k * h k` converges absolutely and its norm is at most `t/2 * ∑ d k^2 + B * ∑ 1/(1+k^2) / (2t)` for every `t > 0`. -/
@[blueprint "thm:rh-connesvs-summable-mul-bound"]
theorem summable_mul_bound (d : ℤ → ℝ) (h : ℤ → ℂ) (B : ℝ)
    (hh : ∀ k, ‖h k‖ ^ 2 ≤ B * (1 / (1 + (k : ℝ) ^ 2))) (hd : Summable fun k => d k ^ 2)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun k => ‖(d k : ℂ) * h k‖) ∧
    ‖∑' k, (d k : ℂ) * h k‖ ≤
      t / 2 * ∑' k, d k ^ 2 + B * (∑' k : ℤ, 1 / (1 + (k : ℝ) ^ 2)) / (2 * t) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_summable_mul_bound.solution

end

end RH.ConnesVS
