-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.aeval_mul_sub_eq_zero
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_aeval_mul_sub_eq_zero
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_ComponentGroup

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

open ModularCurve in
/-- If `R(Bx) = 0` on the degree-zero lattice, where `Bx` is `B` acting by `D ↦ B D`, and every column of `B` sums to `c`,
then `R(B)(B − c) = 0` as an integer matrix. On the proof path: `c = ℓ + 1`, the photon eigenvalue; the factor `B − c`
carries every vector into the degree-zero lattice. -/
@[blueprint "thm:rhintake-brandtramanujan-aeval-mul-sub-eq-zero"]
theorem aeval_mul_sub_eq_zero {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℤ) (c : ℤ)
    (hcol : ∀ i, ∑ j, B j i = c) (R : ℤ[X])
    (Bx : Module.End ℤ (characterLattice S)) (hBx : ∀ x, (Bx x : S → ℤ) = B *ᵥ (x : S → ℤ))
    (hR : ∀ x, aeval Bx R x = 0) :
    aeval B (R * (X - C c)) = 0 := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_aeval_mul_sub_eq_zero.solution

end

end RHIntake.BrandtRamanujan
