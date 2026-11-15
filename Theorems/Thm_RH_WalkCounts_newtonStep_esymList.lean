-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.newtonStep_esymList
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WalkCounts_newtonStep_esymList
import Definitions.Def_U63_NewtonBridge
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {n : ℕ}

/-- One step of the recursion on the true lists: from `[e_0, …, e_j]` and the traces it appends `e_{j+1}`. -/
@[blueprint "thm:rh-walkcounts-newtonstep-esymlist"]
theorem newtonStep_esymList (M : Matrix (Fin n) (Fin n) ℚ) (j : ℕ) (hj : j < n) :
    newtonStep (traces M) (esymList M j) j = esymList M (j + 1) := by p2m_exact_reverting @P2MW.S_RH_WalkCounts_newtonStep_esymList.solution

end

end RH.WalkCounts
