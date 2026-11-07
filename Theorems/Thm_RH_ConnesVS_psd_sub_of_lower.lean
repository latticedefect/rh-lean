-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.psd_sub_of_lower
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_psd_sub_of_lower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- If `A` is Hermitian and `lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v` for all `v`, then `A - lam • 1` is positive semidefinite. -/
@[blueprint "thm:rh-connesvs-psd-sub-of-lower"]
theorem psd_sub_of_lower (A : Matrix ι ι ℝ) (hH : A.IsHermitian) (lam : ℝ)
    (h : ∀ v : ι → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) :
    (A - lam • (1 : Matrix ι ι ℝ)).PosSemidef := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_psd_sub_of_lower.solution

end

end RH.ConnesVS
