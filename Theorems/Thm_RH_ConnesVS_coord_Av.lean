-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.coord_Av
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_coord_Av
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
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

/-- If `e` is orthonormal, complete, and `A *ᵥ e i = μ i • e i`, then `e j ⬝ᵥ A *ᵥ v = μ j * (e j ⬝ᵥ v)`. -/
@[blueprint "thm:rh-connesvs-coord-av"]
theorem coord_Av (v : ι → ℝ) (j : ι) : e j ⬝ᵥ A *ᵥ v = μ j * (e j ⬝ᵥ v) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_coord_Av.solution

end

end RH.ConnesVS
