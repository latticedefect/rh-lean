-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.elemList_traces
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WalkCounts_elemList_traces
import Definitions.Def_U63_NewtonBridge
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {n : ℕ}

/-- **The bridge.** On the walk counts `Tr M, …, Tr M^n` of an `n × n` rational matrix, the Faddeev–LeVerrier recursion
returns `[e_0, …, e_n]`, the coefficients of the characteristic polynomial up to sign. -/
@[blueprint "thm:rh-walkcounts-elemlist-traces"]
theorem elemList_traces (M : Matrix (Fin n) (Fin n) ℚ) : elemList (traces M) = esymList M n := by p2m_exact_reverting @P2MW.S_RH_WalkCounts_elemList_traces.solution

end

end RH.WalkCounts
