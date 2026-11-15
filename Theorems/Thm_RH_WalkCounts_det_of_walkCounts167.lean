-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.det_of_walkCounts167
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WalkCounts_det_of_walkCounts167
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

/-- A `15 × 15` rational matrix whose first fifteen walk counts are the thesis's has determinant `−27`. What remains
for `B₂(167)` itself is that its traces are these numbers. -/
@[blueprint "thm:rh-walkcounts-det-of-walkcounts167"]
theorem det_of_walkCounts167 (B : Matrix (Fin 15) (Fin 15) ℚ) (h : traces B = walkCounts167) : B.det = -27 := by p2m_exact_reverting @P2MW.S_RH_WalkCounts_det_of_walkCounts167.solution

end

end RH.WalkCounts
