-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.aeval_normPoly_eq_zero_of_torsion
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_aeval_normPoly_eq_zero_of_torsion
import Definitions.Def_U64_RamanujanOfToric
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- On an abelian group `J` with an automorphism `σ` and an endomorphism `T`: if `σ² − Tσ + ℓ = 0` and `P(σ) = 0` on the
`N`-torsion, then `R(T) = 0` on the `N`-torsion. On the proof path: `J = J₀(q)(ℚ̄)`, `σ` a Frobenius at `ℓ`, `T = T_ℓ`,
`N = r^n`; Eichler–Shimura gives the first hypothesis and the Weil polynomial of `X₀(q)` mod `ℓ` the second. -/
@[blueprint "thm:rhintake-brandtramanujan-aeval-normpoly-eq-zero-of-torsion"]
theorem aeval_normPoly_eq_zero_of_torsion {J : Type*} [AddCommGroup J] (ℓ : ℕ) (P : ℤ[X]) (N : ℕ)
    (σ : J ≃+ J) (T : J →+ J)
    (hES : ∀ z : J, N • z = 0 → σ (σ z) - T (σ z) + ℓ • z = 0)
    (hW : ∀ z : J, N • z = 0 → aeval (σ : J →+ J).toIntLinearMap P z = 0)
    (z : J) (hz : N • z = 0) :
    aeval T.toIntLinearMap (normPoly ℓ P) z = 0 := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_aeval_normPoly_eq_zero_of_torsion.solution

end

end RHIntake.BrandtRamanujan
