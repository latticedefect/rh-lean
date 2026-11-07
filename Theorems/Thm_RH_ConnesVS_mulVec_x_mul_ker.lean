-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.mulVec_x_mul_ker
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_mulVec_x_mul_ker
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If Q ξ = 0 and (x_i - x_j)Q_ij = b_i - b_j, then the i-th entry of Q(x∘ξ) is Σ_j b_j ξ_j - (Σ_j ξ_j) b_i. -/
@[blueprint "thm:rh-connesvs-mulvec-x-mul-ker"]
theorem mulVec_x_mul_ker (x b : ι → ℝ) (Q : Matrix ι ι ℝ)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ) (hξ : Q *ᵥ ξ = 0) (i : ι) :
    (Q *ᵥ (x * ξ)) i = (∑ j, b j * ξ j) - (∑ j, ξ j) * b i := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_mulVec_x_mul_ker.solution

end

end RH.ConnesVS
