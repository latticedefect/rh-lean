-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.aeval_eq_zero_of_eigen
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_aeval_eq_zero_of_eigen
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- If `Q(B) = 0` for an integer matrix `B`, every complex eigenvalue `μ` of `B` is a root of `Q`. -/
@[blueprint "thm:rhintake-brandtramanujan-aeval-eq-zero-of-eigen"]
theorem aeval_eq_zero_of_eigen {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℤ) (Q : ℤ[X])
    (hQ : aeval B Q = 0) (v : S → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (hev : (B.map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    aeval μ Q = 0 := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_aeval_eq_zero_of_eigen.solution

end

end RHIntake.BrandtRamanujan
