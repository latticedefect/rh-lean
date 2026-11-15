-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.esym_card
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WalkCounts_esym_card
import Definitions.Def_U63_NewtonBridge
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `e_n = det M` for an `n × n` matrix: the last elementary symmetric function is the determinant. -/
@[blueprint "thm:rh-walkcounts-esym-card"]
theorem esym_card (M : Matrix ι ι R) : esym M (Fintype.card ι) = M.det := by p2m_exact_reverting @P2MW.S_RH_WalkCounts_esym_card.solution

end

end RH.WalkCounts
