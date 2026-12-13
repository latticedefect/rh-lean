-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer) :: RH.GluedGenus.sqrtNeg, RH.GluedGenus.instMulActionAbsoluteGaloisGroupRatAlgebraicClosure, RH.GluedGenus.galE, RH.GluedGenus.SplitsIn, RH.GluedGenus.HasGaloisRepOverAt, RH.GluedGenus.UnitaryGenus, RH.GluedGenus.UnitaryGenus.rec, RH.GluedGenus.UnitaryGenus.noConfusion, RH.GluedGenus.UnitaryGenus.casesOn, RH.GluedGenus.UnitaryGenus.mk.noConfusion, RH.GluedGenus.UnitaryGenus.mk, RH.GluedGenus.UnitaryGenus.κ, RH.GluedGenus.UnitaryGenus.instFintype, RH.GluedGenus.UnitaryGenus.rank, RH.GluedGenus.UnitaryGenus.nbr, RH.GluedGenus.heckeAtU, RH.GluedGenus.IsUnitaryEigen, RH.GluedGenus.UnitaryHolonomyAt, RH.GluedGenus.UnitaryTransfer, RH.GluedGenus.QuadraticDescent, RH.GluedGenus.unitaryE8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean; laid out at the pin as module Plans.Dec12.UnitaryTransfer = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.TypeTags
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GluedGenus

section
open Polynomial

/-- A square root of `-D` in `ℚ̄`. -/
noncomputable def sqrtNeg (D : ℕ) : AlgebraicClosure ℚ :=
  Classical.choose (IsAlgClosed.exists_root (X ^ 2 + C (D : AlgebraicClosure ℚ))
    (by rw [degree_X_pow_add_C (by norm_num)]; norm_num))

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

noncomputable instance : MulAction (Field.absoluteGaloisGroup ℚ) (AlgebraicClosure ℚ) :=
  inferInstanceAs (MulAction (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (AlgebraicClosure ℚ))

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- `Gal(ℚ̄/ℚ(√-D))`: the elements of the absolute Galois group of `ℚ` that fix `√-D`. -/
noncomputable def galE (D : ℕ) : Subgroup (Field.absoluteGaloisGroup ℚ) := MulAction.stabilizer _ (sqrtNeg D)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- Some Frobenius element at `p` fixes `√-D`: `p` has a prime of residue degree one in `ℚ(√-D)` (for `p ∤ 2D`, `p` splits
there). -/
def SplitsIn (D p : ℕ) : Prop := ∃ σ : galE D, IsFrobeniusAt σ p

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- A continuous representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` on `ℚ̄_ℓ ^ n` whose Frobenius elements at every prime `p ∤ 2Dℓ`
have trace `a p`. Over `E` only the Frobenius elements that lie in `Gal(ℚ̄/E)` are constrained, so these are the primes
split in `E`. -/
def HasGaloisRepOverAt (ℓ : ℕ) [Fact ℓ.Prime] (D n : ℕ) (a : ℕ → ℚ) : Prop :=
  ∃ ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
    Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ : galE D, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- A genus of definite Hermitian lattices over `ℚ(√-D)`, as data: classes `κ`, the rank, automorphism orders, and
`nbr p i j` the number of neighbours at a rational prime `p` split in `ℚ(√-D)` (along one of its two places) of a lattice
of class `i` that lie in class `j`. On the gluing picture it is where the orthogonal genus goes after `⊗ 𝒪_E`. -/
structure UnitaryGenus (D : ℕ) where
  κ : Type
  [instFintype : Fintype κ]
  [instDecEq : DecidableEq κ]
  rank : ℕ
  aut : κ → ℕ
  aut_pos : ∀ i, 0 < aut i
  nbr : ℕ → κ → κ → ℕ

attribute [instance] UnitaryGenus.instFintype UnitaryGenus.instDecEq

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- The gluing operator of the unitary genus at `p`. -/
def heckeAtU {D : ℕ} (U : UnitaryGenus D) (p : ℕ) : Matrix U.κ U.κ ℚ := Matrix.of fun i j => (U.nbr p i j : ℚ)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- `g` is a nonzero common eigenvector of the unitary gluing operators at the split primes, eigenvalue `b p` at `p`. -/
def IsUnitaryEigen {D : ℕ} (U : UnitaryGenus D) (g : U.κ → ℚ) (b : ℕ → ℚ) : Prop :=
  g ≠ 0 ∧ ∀ p, p.Prime → SplitsIn D p → (heckeAtU U p).mulVec g = b p • g

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- grh-compact's `SphericalCompat`, the trace part, at `ℓ`: every eigen-system of the unitary genus is the Frobenius
traces of a continuous representation of `Gal(ℚ̄/ℚ(√-D))` of dimension the rank. -/
def UnitaryHolonomyAt (ℓ : ℕ) [Fact ℓ.Prime] {D : ℕ} (U : UnitaryGenus D) : Prop :=
  ∀ g b, IsUnitaryEigen U g b → HasGaloisRepOverAt ℓ D U.rank b

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- The transfer from the orthogonal genus to the unitary one: equal rank, and every eigen-system of the gluing of `G`
is an eigen-system of the gluing of `U` with the same values at the primes split in `ℚ(√-D)`. -/
def UnitaryTransfer (G : GluedGenus) {D : ℕ} (U : UnitaryGenus D) : Prop :=
  U.rank = G.rank ∧ ∀ f a, IsHeckeEigen G f a →
    ∃ g b, IsUnitaryEigen U g b ∧ ∀ p, p.Prime → SplitsIn D p → b p = a p

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- **Descent (hypothesis).** If for every imaginary quadratic field `ℚ(√-D)` the system `a` is the Frobenius traces of
a continuous `n`-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ(√-D))`, it is the Frobenius traces of one of
`Gal(ℚ̄/ℚ)`. The last step of the chain; grh-compact descends along quadratic steps in place of the patching lemma. -/
def QuadraticDescent (n ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ a : ℕ → ℚ, (∀ D, Squarefree D → 0 < D → HasGaloisRepOverAt ℓ D n a) → HasGaloisRep n a

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Polynomial

/-- A unitary genus datum over `ℚ(√-D)` with one class, rank 8, and `E8`'s neighbour counts. -/
abbrev unitaryE8 (D : ℕ) : UnitaryGenus D where
  κ := Fin 1
  rank := 8
  aut _ := 1
  aut_pos _ := one_pos
  nbr p _ _ := e8Neighbours p

end

end RH.GluedGenus
