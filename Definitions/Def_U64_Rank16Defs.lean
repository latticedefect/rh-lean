-- GENERATED definitions from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Defs.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Defs) :: RH.Rank16Holonomy.mulTrunc, RH.Rank16Holonomy.oneSubXPow, RH.Rank16Holonomy.etaPow24, RH.Rank16Holonomy.tau, RH.Rank16Holonomy.N16, RH.Rank16Holonomy.mu16, RH.Rank16Holonomy.CLSpectrum, RH.Rank16Holonomy.DeligneDelta, RH.Rank16Holonomy.CyclotomicAt
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Defs.lean; laid out at the pin as module Plans.Dec13.Rank16Defs = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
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

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- Product of two coefficient lists, truncated at degree `N`. -/
def mulTrunc (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n => ((List.range (n + 1)).map fun i => a.getD i 0 * b.getD (n - i) 0).sum

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- `1 − X^k` (`k ≥ 1`) as a coefficient list up to degree `N`. -/
def oneSubXPow (N k : ℕ) : List ℤ :=
  (List.range (N + 1)).map fun i => if i = 0 then 1 else if i = k then -1 else 0

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- The coefficients up to degree `N` of `∏_{k=1}^{N} (1 − X^k)^{24}`. -/
def etaPow24 (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun acc k => (List.replicate 24 (oneSubXPow N (k + 1))).foldl (mulTrunc N) acc)
    ((List.range (N + 1)).map fun i => if i = 0 then 1 else 0)

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- Ramanujan's `τ(n)`: the coefficient of `q^n` in `Δ = q ∏_{k ≥ 1} (1 − q^k)^{24}`. -/
def tau (n : ℕ) : ℤ := (etaPow24 n).getD (n - 1) 0

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- The Frobenius trace of the constants: `1 + p + ⋯ + p¹⁴ + p⁷`. -/
def N16 (p : ℕ) : ℚ := ∑ j ∈ Finset.range 15, (p : ℚ) ^ j + (p : ℚ) ^ 7

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- The Frobenius trace of `(405, −286)`: `τ(p)(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`. -/
def mu16 (p : ℕ) : ℚ :=
  (tau p : ℚ) * (1 + p + p ^ 2 + p ^ 3) + ∑ j ∈ Finset.range 7, (p : ℚ) ^ (j + 4) + (p : ℚ) ^ 7

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- **Node (Chenevier–Lannes).** At every odd prime the gluing operator acts by `N16 p` on the constants and by `mu16 p`
on `(405, −286)`. -/
def CLSpectrum (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : Prop :=
  ∀ p, p.Prime → p ≠ 2 →
    (heckeAt (rank16 nbrOdd) p).mulVec ![1, 1] = N16 p • ![1, 1] ∧
    (heckeAt (rank16 nbrOdd) p).mulVec ![405, -286] = mu16 p • ![405, -286]

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- **Node (Deligne 1969).** A continuous `ℓ`-adic representation of `Gal(ℚ̄/ℚ)` of dimension `2` with Frobenius traces
`τ(p)` outside a finite set: the Galois representation of `Δ`. -/
def DeligneDelta (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ),
    Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (tau p)

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- The `ℓ`-adic cyclotomic character: continuous, with value `p` at every Frobenius over `p ≠ ℓ`. -/
def CyclotomicAt (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ χ : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ,
    Continuous (fun σ => (χ σ : PadicAlgCl ℓ)) ∧
    ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p → (χ σ : PadicAlgCl ℓ) = p

end

end RH.Rank16Holonomy
