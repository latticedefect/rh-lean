-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.charpolyRev_newton
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_charpolyRev_newton
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Newton's identities for a matrix: with `c_m` the coefficients of `det(1 − X W)`,
`(n + 1) c_{n+1} + Σ_{i + j = n} c_i Tr(W^{j+1}) = 0`. The coefficientwise form of `charpolyRev_logDeriv`. -/
@[blueprint "thm:rh-iharakm-charpolyrev-newton"]
theorem charpolyRev_newton (W : Matrix ι ι R) (n : ℕ) :
    W.charpolyRev.coeff (n + 1) * ((n : R) + 1) +
      ∑ p ∈ antidiagonal n, W.charpolyRev.coeff p.1 * trace (W ^ (p.2 + 1)) = 0 := by p2m_exact_reverting @P2MW.S_RH_IharaKM_charpolyRev_newton.solution

end

end RH.IharaKM
