-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.psd_sub_of_eigenvalues
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_psd_sub_of_eigenvalues
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If lam is at most every eigenvalue of a real Hermitian matrix Q, then Q - lam·1 is positive semidefinite. -/
@[blueprint "thm:rh-connesvs-psd-sub-of-eigenvalues"]
theorem psd_sub_of_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ)
    (hH : Q.IsHermitian) (lam : ℝ) (h : ∀ i, lam ≤ hH.eigenvalues i) :
    (Q - lam • (1 : Matrix n n ℝ)).PosSemidef := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_psd_sub_of_eigenvalues.solution

end

end RH.ConnesVS
