-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.det_eq_of_traces_eq
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WalkCounts_det_eq_of_traces_eq
import Definitions.Def_U63_NewtonBridge
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {n : ℕ}

/-- The traces of the first `n` powers fix the determinant: two `n × n` rational matrices with the same walk counts
have the same determinant. -/
@[blueprint "thm:rh-walkcounts-det-eq-of-traces-eq"]
theorem det_eq_of_traces_eq (M N : Matrix (Fin n) (Fin n) ℚ) (h : traces M = traces N) : M.det = N.det := by p2m_exact_reverting @P2MW.S_RH_WalkCounts_det_eq_of_traces_eq.solution

end

end RH.WalkCounts
