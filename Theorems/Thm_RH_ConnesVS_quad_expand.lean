-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.quad_expand
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_quad_expand
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology
variable (A : Matrix ι ι ℝ) (e : ι → ι → ℝ) (μ : ι → ℝ)
  (horth : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
  (heig : ∀ i, A *ᵥ e i = μ i • e i)
  (hcomp : ∀ v : ι → ℝ, v = ∑ i, (e i ⬝ᵥ v) • e i)
include hcomp
include horth heig

/-- If `e` is an orthonormal complete eigenbasis of `A` with eigenvalues `μ`, then `v ⬝ᵥ A *ᵥ v = ∑ i, μ i * (e i ⬝ᵥ v) ^ 2`. -/
@[blueprint "thm:rh-connesvs-quad-expand"]
theorem quad_expand (v : ι → ℝ) : v ⬝ᵥ A *ᵥ v = ∑ i, μ i * (e i ⬝ᵥ v) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_quad_expand.solution

end

end RH.ConnesVS
