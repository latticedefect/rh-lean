-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.charpolyRev_logDeriv
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_charpolyRev_logDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithmic derivative of `det(1 − X W)`, truncated at any order `N`:
`(det(1 − XW))′ + det(1 − XW) · Σ_{j < N} Tr(W^{j+1}) X^j` is `X^N` times a polynomial. So
`−(det(1 − XW))′ / det(1 − XW) = Σ_j Tr(W^{j+1}) X^j` as power series, over any commutative ring. -/
@[blueprint "thm:rh-iharakm-charpolyrev-logderiv"]
theorem charpolyRev_logDeriv (W : Matrix ι ι R) (N : ℕ) :
    derivative W.charpolyRev + W.charpolyRev * ∑ j ∈ range N, C (trace (W ^ (j + 1))) * X ^ j =
      X ^ N * -trace (adjugate (1 - (X : R[X]) • W.map C) * (W.map C) ^ (N + 1)) := by p2m_exact_reverting @P2MW.S_RH_IharaKM_charpolyRev_logDeriv.solution

end

end RH.IharaKM
