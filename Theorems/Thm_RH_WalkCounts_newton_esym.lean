-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.newton_esym
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WalkCounts_newton_esym
import Definitions.Def_U63_NewtonBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Newton's identities in the Faddeev–LeVerrier form:
`(k + 1) e_{k+1} = Σ_{i ≤ k} (−1)^i e_{k−i} Tr(M^{i+1})`, over any commutative ring. From
`RH.IharaKM.charpolyRev_newton`. -/
@[blueprint "thm:rh-walkcounts-newton-esym"]
theorem newton_esym (M : Matrix ι ι R) (k : ℕ) :
    ((k : R) + 1) * esym M (k + 1) =
      ∑ i ∈ range (k + 1), (-1) ^ i * esym M (k - i) * trace (M ^ (i + 1)) := by p2m_exact_reverting @P2MW.S_RH_WalkCounts_newton_esym.solution

end

end RH.WalkCounts
