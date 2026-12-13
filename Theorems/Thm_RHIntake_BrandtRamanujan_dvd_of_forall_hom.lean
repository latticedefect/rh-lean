-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.dvd_of_forall_hom
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_dvd_of_forall_hom
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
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
/-- A degree-zero vector on which every homomorphism to `G` killed by `N` vanishes has every coordinate divisible by
`N`, when `G` has an element of exact order `N`. On the proof path: the toric part of `J₀(q)` is `Hom(X, k̄ˣ)`, and
`k̄ˣ` has elements of every order `r^n`, `r ≠ q`. -/
@[blueprint "thm:rhintake-brandtramanujan-dvd-of-forall-hom"]
theorem dvd_of_forall_hom {S : Type*} [Fintype S] {G : Type*} [CommGroup G] {N : ℕ} {ζ : G}
    (hζ : IsPrimitiveRoot ζ N) (v : characterLattice S)
    (hv : ∀ φ : characterLattice S →+ Additive G, N • φ = 0 → φ v = 0) (s : S) :
    (N : ℤ) ∣ (v : S → ℤ) s := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_dvd_of_forall_hom.solution

end

end RHIntake.BrandtRamanujan
