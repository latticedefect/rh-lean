-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.aeval_eq_of_eqOn_torsion
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_aeval_eq_of_eqOn_torsion
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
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
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- Two endomorphisms that agree on the `N`-torsion agree there with every polynomial. -/
@[blueprint "thm:rhintake-brandtramanujan-aeval-eq-of-eqon-torsion"]
theorem aeval_eq_of_eqOn_torsion {A : Type*} [AddCommGroup A] (N : ℕ) (f g : Module.End ℤ A)
    (h : ∀ a, N • a = 0 → f a = g a) (p : ℤ[X]) (a : A) (ha : N • a = 0) :
    aeval f p a = aeval g p a := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_aeval_eq_of_eqOn_torsion.solution

end

end RHIntake.BrandtRamanujan
