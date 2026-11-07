-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.spec_coords
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_spec_coords
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- A real Hermitian matrix has an orthonormal family of eigenvectors e_i with eigenvalues μ_i that spans, so every vector equals the sum of its coordinates times the e_i. -/
@[blueprint "thm:rh-connesvs-spec-coords"]
theorem spec_coords (A : Matrix ι ι ℝ) (hH : A.IsHermitian) :
    ∃ (e : ι → ι → ℝ) (μ : ι → ℝ),
      (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      (∀ i, A *ᵥ e i = μ i • e i) ∧
      (∀ v : ι → ℝ, v = ∑ i, (e i ⬝ᵥ v) • e i) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_spec_coords.solution

end

end RH.ConnesVS
