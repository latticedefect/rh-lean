-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.ramanujan_of_toric
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_ramanujan_of_toric
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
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
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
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
/-- **Ramanujan from the toric part.** Let `B` be an integer matrix on a finite set `S` whose columns sum to `ℓ + 1`.
Suppose an abelian group `J` carries an automorphism `σ` and an endomorphism `T` with `σ² − Tσ + ℓ = 0` and `P(σ) = 0`
on its `r^n`-torsion for every `n` (`r ≥ 2`), where every complex root of `P` has absolute value `√ℓ`; and `J` contains,
through an injective `ι` compatible with `T`, a group `Tor ≃ Hom(X, G)` (`X` the degree-zero lattice of `S`, `G` with
elements of every order `r^n`) on which `T` acts by precomposition with `D ↦ B D`. Then every complex eigenvalue
`μ ≠ ℓ + 1` of `B` has `|μ| ≤ 2√ℓ`. On the proof path: with `J = J₀(q)(ℚ̄)`, `σ` a Frobenius at `ℓ`, `T = T_ℓ`, `Tor`
the toric part at `q`, `S` the supersingular points mod `q` and `B` the Brandt matrix `B(ℓ)`, this is
`brandt_ramanujan`, the input to the `ramanujan` field of `RH.BrandtTower`. -/
@[blueprint "thm:rhintake-brandtramanujan-ramanujan-of-toric"]
theorem ramanujan_of_toric {S : Type*} [Fintype S] [DecidableEq S]
    (B : Matrix S S ℤ) (ℓ : ℕ) (hℓ : 0 < ℓ) (hcol : ∀ i, ∑ j, B j i = (ℓ : ℤ) + 1)
    (P : ℤ[X]) (hP : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (r : ℕ) (hr : 2 ≤ r)
    {J : Type*} [AddCommGroup J] (σ : J ≃+ J) (T : J →+ J)
    (hES : ∀ (n : ℕ) (z : J), (r ^ n) • z = 0 → σ (σ z) - T (σ z) + ℓ • z = 0)
    (hW : ∀ (n : ℕ) (z : J), (r ^ n) • z = 0 → aeval (σ : J →+ J).toIntLinearMap P z = 0)
    {Tor : Type*} [AddCommGroup Tor] (ι : Tor →+ J) (hι : Function.Injective ι)
    (Tℓ : Tor →+ Tor) (hTℓ : ∀ y, ι (Tℓ y) = T (ι y))
    {G : Type*} [CommGroup G] (hG : ∀ n : ℕ, ∃ ζ : G, IsPrimitiveRoot ζ (r ^ n))
    (ε : Tor ≃+ (characterLattice S →+ Additive G))
    (Bx : Module.End ℤ (characterLattice S)) (hBx : ∀ x, (Bx x : S → ℤ) = B *ᵥ (x : S → ℤ))
    (hε : ∀ y x, ε (Tℓ y) x = ε y (Bx x))
    (v : S → ℂ) (hv : v ≠ 0) (μ : ℂ) (hev : (B.map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v)
    (hne : μ ≠ (ℓ : ℂ) + 1) :
    ‖μ‖ ≤ 2 * Real.sqrt ℓ := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_ramanujan_of_toric.solution

end

end RHIntake.BrandtRamanujan
