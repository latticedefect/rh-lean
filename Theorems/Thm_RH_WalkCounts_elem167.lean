-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.elem167
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WalkCounts_elem167
import Definitions.Def_U63_NewtonBridge
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {n : ℕ}

/-- The recursion on the thesis's walk counts returns `[1, 4, −17, −78, 99, 578, −212, −2066, 10, 3778, 550, −3351, −710,
1113, 324, −27]` (the thesis's `elem167`, there by compiled evaluation; here by the kernel). -/
@[blueprint "thm:rh-walkcounts-elem167"]
theorem elem167 :
    elemList walkCounts167 =
      [1, 4, -17, -78, 99, 578, -212, -2066, 10, 3778, 550, -3351, -710, 1113, 324, -27] := by p2m_exact_reverting @P2MW.S_RH_WalkCounts_elem167.solution

end

end RH.WalkCounts
