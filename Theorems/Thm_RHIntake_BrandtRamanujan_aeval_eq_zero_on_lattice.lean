-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_aeval_eq_zero_on_lattice
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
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
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_ComponentGroup

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

open ModularCurve in
/-- If `R(T) = 0` on the `r^n`-torsion of `J` for every `n`, and `J` contains `Hom(X, G)` (as `Tor`, through an injective
`ι`) with `T` acting there by precomposition with `Bx`, and `G` has elements of every order `r^n`, then `R(Bx) = 0` on the
degree-zero lattice `X`. On the proof path: `Tor` is the toric part of `J₀(q)` at `q`, `Bx` the Brandt matrix on
degree-zero divisors of supersingular points. -/
@[blueprint "thm:rhintake-brandtramanujan-aeval-eq-zero-on-lattice"]
theorem aeval_eq_zero_on_lattice {S : Type*} [Fintype S] (R : ℤ[X]) (r : ℕ) (hr : 2 ≤ r)
    {J : Type*} [AddCommGroup J] (T : J →+ J)
    (hR : ∀ (n : ℕ) (z : J), (r ^ n) • z = 0 → aeval T.toIntLinearMap R z = 0)
    {Tor : Type*} [AddCommGroup Tor] (ι : Tor →+ J) (hι : Function.Injective ι)
    (Tℓ : Tor →+ Tor) (hTℓ : ∀ y, ι (Tℓ y) = T (ι y))
    {G : Type*} [CommGroup G] (hG : ∀ n : ℕ, ∃ ζ : G, IsPrimitiveRoot ζ (r ^ n))
    (ε : Tor ≃+ (characterLattice S →+ Additive G))
    (Bx : Module.End ℤ (characterLattice S))
    (hε : ∀ y x, ε (Tℓ y) x = ε y (Bx x)) (x : characterLattice S) :
    aeval Bx R x = 0 := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_aeval_eq_zero_on_lattice.solution

end

end RHIntake.BrandtRamanujan
