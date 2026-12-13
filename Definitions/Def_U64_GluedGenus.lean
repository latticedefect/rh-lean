-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.casesOn, RH.GluedGenus.rec, RH.GluedGenus.noConfusion, RH.GluedGenus, RH.GluedGenus.mk.noConfusion, RH.GluedGenus.mk, RH.GluedGenus.ι, RH.GluedGenus.instFintype, RH.GluedGenus.rank, RH.GluedGenus.aut, RH.GluedGenus.aut_pos, RH.GluedGenus.nbr, RH.GluedGenus.theta, RH.GluedGenus.mass, RH.GluedGenus.heckeAt, RH.GluedGenus.siegelMass, RH.GluedGenus.BalancedAt, RH.GluedGenus.Balanced, RH.GluedGenus.IsHeckeEigen, RH.GluedGenus.Zbar, RH.GluedGenus.instIsAlgebraicRatAlgebraicClosure, RH.GluedGenus.restrictToZbar, RH.GluedGenus.IsFrobeniusAt, RH.GluedGenus.HasGaloisRep, RH.GluedGenus.GlobalHolonomy, RH.GluedGenus.e8Neighbours, RH.GluedGenus.rank8, RH.GluedGenus.nbr16Two, RH.GluedGenus.rank16, RH.GluedGenus.balancedAt_rank16_two
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Quotient
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Unique
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.SetTheory.Cardinal.Finite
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
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Defs

namespace RH

section

/-- A genus of glued lattices, as data: finitely many classes `ι`, the rank, the order `aut i` of the
automorphism group of class `i`, `nbr p i j` the number of Kneser `p`-neighbours of a lattice of class
`i` that lie in class `j`, and `theta i n` the number of vectors of norm `2n` in class `i`. On the
gluing picture this is the object across all places: gluing across `p` is the `p`-neighbour step,
gluing across 2 is the Z₂ gluing. -/
structure GluedGenus where
  ι : Type
  [instFintype : Fintype ι]
  [instDecEq : DecidableEq ι]
  rank : ℕ
  aut : ι → ℕ
  aut_pos : ∀ i, 0 < aut i
  nbr : ℕ → ι → ι → ℕ
  theta : ι → ℕ → ℕ

attribute [instance] GluedGenus.instFintype GluedGenus.instDecEq

end

end RH

namespace RH.GluedGenus

section

/-- The mass `∑ᵢ 1 / |Aut i|` of the genus: the left side of Siegel's mass formula. -/
def mass (G : GluedGenus) : ℚ := ∑ i, 1 / (G.aut i : ℚ)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The gluing operator at `p`: the matrix of `p`-neighbour counts, acting on functions on the
classes by `(T f) i = ∑ⱼ nbr p i j * f j`. -/
def heckeAt (G : GluedGenus) (p : ℕ) : Matrix G.ι G.ι ℚ := Matrix.of fun i j => (G.nbr p i j : ℚ)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The Smith–Minkowski–Siegel mass of even unimodular lattices of rank `n` (`n ≡ 0 mod 8`):
`|B_{n/2}| / n * ∏_{j=1}^{n/2-1} |B_{2j}| / (4j)`, with Mathlib's Bernoulli numbers. The right side of
the mass formula, the product over all places. -/
noncomputable def siegelMass (n : ℕ) : ℚ :=
  |bernoulli (n / 2)| / n * ∏ j ∈ Finset.Icc 1 (n / 2 - 1), |bernoulli (2 * j)| / (4 * j)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- Reciprocity of the gluing at `p` (Kneser, Eichler): `nbr p i j * |Aut j| = nbr p j i * |Aut i|`,
that is, `T_p` is self-adjoint for the mass inner product `⟨f, g⟩ = ∑ᵢ f i g i / |Aut i|`. -/
def BalancedAt (G : GluedGenus) (p : ℕ) : Prop :=
  ∀ i j, G.nbr p i j * G.aut j = G.nbr p j i * G.aut i

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- Reciprocity of the gluing at every prime. -/
def Balanced (G : GluedGenus) : Prop := ∀ p, p.Prime → BalancedAt G p

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- `f` is a nonzero common eigenvector of the gluing operators at every prime, with eigenvalue
`a p` at `p`. The eigen-systems are what the global holonomy must carry. -/
def IsHeckeEigen (G : GluedGenus) (f : G.ι → ℚ) (a : ℕ → ℚ) : Prop :=
  f ≠ 0 ∧ ∀ p, p.Prime → (heckeAt G p).mulVec f = a p • f

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The algebraic integers: the integral closure of `ℤ` in `ℚ̄`. -/
abbrev Zbar : Type := integralClosure ℤ (AlgebraicClosure ℚ)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

instance : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- An element of the absolute Galois group of `ℚ`, restricted to the algebraic integers. -/
noncomputable def restrictToZbar (σ : Field.absoluteGaloisGroup ℚ) : Zbar ≃ₐ[ℤ] Zbar :=
  galRestrict ℤ ℚ (AlgebraicClosure ℚ) Zbar σ

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- `σ` in the absolute Galois group of `ℚ` is an arithmetic Frobenius element at the prime `p`: there
is a prime `Q` of the algebraic integers over `p` with `σ x ≡ x ^ p (mod Q)` for every algebraic integer
`x` (Mathlib's `AlgHom.IsArithFrobAt`). These are the real Frobenius elements, so the trace condition
of the holonomy is a condition on the real Galois group. -/
def IsFrobeniusAt (σ : Field.absoluteGaloisGroup ℚ) (p : ℕ) : Prop :=
  ∃ Q : Ideal Zbar, Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} ∧
    (restrictToZbar σ).toAlgHom.IsArithFrobAt Q

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- There is a prime `ℓ`, a continuous representation `ρ` of the absolute Galois group of `ℚ` on
`ℚ̄_ℓ ^ n`, and a finite set `S`, such that at every prime `p ∉ S` every Frobenius element at `p` has
trace `a p`. Continuity is what keeps this from being satisfied by an abstract homomorphism. -/
def HasGaloisRep (n : ℕ) (a : ℕ → ℚ) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (S : Finset ℕ),
    Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The global holonomy of the genus, its one open field: every eigen-system of the gluing operators
is the system of Frobenius traces of a continuous `ℓ`-adic representation of the absolute Galois group
of `ℚ` of dimension the rank. Over a function field this is the piece a shtuka supplies. -/
def GlobalHolonomy (G : GluedGenus) : Prop :=
  ∀ f a, IsHeckeEigen G f a → HasGaloisRep G.rank a

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The number of Kneser `p`-neighbours of `E8`: the isotropic lines of `E8 / p E8`,
`(p⁴ - 1)(p³ + 1)/(p - 1) = 1 + p + ⋯ + p⁶ + p³`. -/
def e8Neighbours (p : ℕ) : ℕ := ∑ j ∈ Finset.range 7, p ^ j + p ^ 3

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The genus of rank 8: the single class `E8`, `|Aut E8| = |W(E8)| = 696729600`, every `p`-neighbour
is `E8`, theta counts `240 σ₃(n)`. -/
abbrev rank8 : GluedGenus where
  ι := Fin 1
  rank := 8
  aut _ := 696729600
  aut_pos _ := by norm_num
  nbr p _ _ := e8Neighbours p
  theta _ n := if n = 0 then 1 else 240 * ∑ d ∈ n.divisors, d ^ 3

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The 2-neighbour counts in rank 16, rows and columns `(E8 ⊕ E8, D16⁺)`. -/
def nbr16Two : Fin 2 → Fin 2 → ℕ := ![![14670, 18225], ![12870, 20025]]

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The genus of rank 16: class `0` is `E8 ⊕ E8` (`|Aut| = 2 · 696729600²`), class `1` is `D16⁺`
(`|Aut| = 2¹⁵ · 16!`), both with theta counts `480 σ₇(n)`. The gluing at 2 is `nbr16Two`; at the
other primes it is the input `nbrOdd`. -/
abbrev rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : GluedGenus where
  ι := Fin 2
  rank := 16
  aut := ![2 * 696729600 ^ 2, 2 ^ 15 * Nat.factorial 16]
  aut_pos i := by fin_cases i <;> simp [Nat.factorial_pos]
  nbr p := if p = 2 then nbr16Two else nbrOdd p
  theta _ n := if n = 0 then 1 else 480 * ∑ d ∈ n.divisors, d ^ 7

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- Reciprocity of the gluing at 2 in rank 16. -/
theorem balancedAt_rank16_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : BalancedAt (rank16 nbrOdd) 2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [nbr16Two, Nat.factorial]

end

end RH.GluedGenus
