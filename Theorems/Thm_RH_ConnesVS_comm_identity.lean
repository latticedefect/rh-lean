-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.comm_identity
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_comm_identity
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

/-- For a symmetric matrix Q with (x_i - x_j)Q_ij = b_i - b_j, the pairing u·Q(x∘w) - w·Q(x∘u) equals (Σu)(Σ b_j w_j) - (Σ b_i u_i)(Σw). -/
@[blueprint "thm:rh-connesvs-comm-identity"]
theorem comm_identity (x b : ι → ℝ) (Q : Matrix ι ι ℝ)
    (hsymm : ∀ i j, Q i j = Q j i)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (u w : ι → ℝ) :
    u ⬝ᵥ Q *ᵥ (x * w) - w ⬝ᵥ Q *ᵥ (x * u)
      = (∑ i, u i) * (∑ j, b j * w j) - (∑ i, b i * u i) * (∑ j, w j) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_comm_identity.solution

end

end RH.ConnesVS
