-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.mulVec_comp_involutive
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_mulVec_comp_involutive
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- If `σ` is an involution and `A (σ i) (σ j) = A i j`, then `A *ᵥ (v ∘ σ) = (A *ᵥ v) ∘ σ`. -/
@[blueprint "thm:rh-connesvs-mulvec-comp-involutive"]
theorem mulVec_comp_involutive (A : Matrix ι ι ℝ) (σ : ι → ι) (hσ : Function.Involutive σ)
    (hA : ∀ i j, A (σ i) (σ j) = A i j) (v : ι → ℝ) :
    A *ᵥ (v ∘ σ) = (A *ᵥ v) ∘ σ := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_mulVec_comp_involutive.solution

end

end RH.ConnesVS
