-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.dot_mulVec_comm
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_dot_mulVec_comm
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

/-- For a symmetric real matrix `Q`, `u ⬝ᵥ Q *ᵥ w = w ⬝ᵥ Q *ᵥ u`. -/
@[blueprint "thm:rh-connesvs-dot-mulvec-comm"]
theorem dot_mulVec_comm (Q : Matrix ι ι ℝ) (hsymm : ∀ i j, Q i j = Q j i) (u w : ι → ℝ) :
    u ⬝ᵥ Q *ᵥ w = w ⬝ᵥ Q *ᵥ u := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_dot_mulVec_comm.solution

end

end RH.ConnesVS
