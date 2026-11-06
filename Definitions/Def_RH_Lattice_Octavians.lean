-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.Oct, RH.Connect.Octavians.Oct.mk, RH.Connect.Octavians.Oct.x0, RH.Connect.Octavians.Oct.x1, RH.Connect.Octavians.Oct.x2, RH.Connect.Octavians.Oct.x3, RH.Connect.Octavians.Oct.x4, RH.Connect.Octavians.Oct.x5, RH.Connect.Octavians.Oct.x6, RH.Connect.Octavians.Oct.x7, RH.Connect.Octavians.Oct.mul, RH.Connect.Octavians.Oct.normSq, RH.Connect.Octavians.Oct.dot, RH.Connect.Octavians.Oct.conj, RH.Connect.Octavians.Oct.e, RH.Connect.Octavians.Oct.neg, RH.Connect.Octavians.ofQuat, RH.Connect.Octavians.fanoLines, RH.Connect.Octavians.eI, RH.Connect.Octavians.thirdPoint, RH.Connect.Octavians.lineSets, RH.Connect.Octavians.Omega, RH.Connect.Octavians.halfMul, RH.Connect.Octavians.pairings, RH.Connect.Octavians.OnLine, RH.Connect.Octavians.cartanE8, RH.Connect.Octavians.cartanE8Inv, RH.Connect.Octavians.coxE8, RH.Connect.Octavians.Oct.toVec, RH.Connect.Octavians.Oct.ofVec, RH.Connect.Octavians.simpleRoots, RH.Connect.Octavians.coords, RH.Connect.Octavians.fromCoords, RH.Connect.Octavians.coxAct
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Fin.Basic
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

namespace RH.Connect.Octavians

section
open Matrix

/-- Octonions in coordinates: `x0` real, `x1..x7` the imaginary units in the order of the thesis's `cross` (`0..6`). -/
@[ext] structure Oct (R : Type*) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  x5 : R
  x6 : R
  x7 : R
deriving DecidableEq

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians.Oct

section
open Matrix
variable {R : Type*} [CommRing R]

/-- The product `(a, x)(b, y) = (ab − x·y, a y + b x + x × y)`, `×` the thesis's `OctonionicCrossProduct.cross`. -/
def mul (x y : Oct R) : Oct R :=
  ⟨x.x0 * y.x0 - x.x1 * y.x1 - x.x2 * y.x2 - x.x3 * y.x3 - x.x4 * y.x4 - x.x5 * y.x5 - x.x6 * y.x6 - x.x7 * y.x7,
    x.x0 * y.x1 + y.x0 * x.x1 + (x.x2 * y.x3 - x.x3 * y.x2 + x.x4 * y.x5 - x.x5 * y.x4 - x.x6 * y.x7 + x.x7 * y.x6),
    x.x0 * y.x2 + y.x0 * x.x2 + (- x.x1 * y.x3 + x.x3 * y.x1 + x.x4 * y.x6 - x.x6 * y.x4 + x.x5 * y.x7 - x.x7 * y.x5),
    x.x0 * y.x3 + y.x0 * x.x3 + (x.x1 * y.x2 - x.x2 * y.x1 + x.x4 * y.x7 - x.x7 * y.x4 - x.x5 * y.x6 + x.x6 * y.x5),
    x.x0 * y.x4 + y.x0 * x.x4 + (- x.x1 * y.x5 + x.x5 * y.x1 - x.x2 * y.x6 + x.x6 * y.x2 - x.x3 * y.x7 + x.x7 * y.x3),
    x.x0 * y.x5 + y.x0 * x.x5 + (x.x1 * y.x4 - x.x4 * y.x1 - x.x2 * y.x7 + x.x7 * y.x2 + x.x3 * y.x6 - x.x6 * y.x3),
    x.x0 * y.x6 + y.x0 * x.x6 + (x.x1 * y.x7 - x.x7 * y.x1 + x.x2 * y.x4 - x.x4 * y.x2 - x.x3 * y.x5 + x.x5 * y.x3),
    x.x0 * y.x7 + y.x0 * x.x7 + (- x.x1 * y.x6 + x.x6 * y.x1 + x.x2 * y.x5 - x.x5 * y.x2 + x.x3 * y.x4 - x.x4 * y.x3)⟩

end

end RH.Connect.Octavians.Oct

namespace RH.Connect.Octavians.Oct

section
open Matrix
variable {R : Type*} [CommRing R]

def normSq (x : Oct R) : R := x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 + x.x6 ^ 2 + x.x7 ^ 2

end

end RH.Connect.Octavians.Oct

namespace RH.Connect.Octavians.Oct

section
open Matrix
variable {R : Type*} [CommRing R]

/-- Euclidean dot product. -/
def dot (x y : Oct R) : R :=
  x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 + x.x6 * y.x6 + x.x7 * y.x7

end

end RH.Connect.Octavians.Oct

namespace RH.Connect.Octavians.Oct

section
open Matrix
variable {R : Type*} [CommRing R]

def conj (x : Oct R) : Oct R := ⟨x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5, -x.x6, -x.x7⟩

end

end RH.Connect.Octavians.Oct

namespace RH.Connect.Octavians.Oct

section
open Matrix

/-- Basis element `eₖ`. -/
def e (k : Fin 8) : Oct ℤ :=
  ⟨if k = 0 then 1 else 0, if k = 1 then 1 else 0, if k = 2 then 1 else 0, if k = 3 then 1 else 0,
   if k = 4 then 1 else 0, if k = 5 then 1 else 0, if k = 6 then 1 else 0, if k = 7 then 1 else 0⟩

end

end RH.Connect.Octavians.Oct

namespace RH.Connect.Octavians

section
open Matrix

/-- Negation on `Oct ℤ`. -/
def Oct.neg (x : Oct ℤ) : Oct ℤ := ⟨-x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5, -x.x6, -x.x7⟩

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

open scoped Quaternion in
/-- Mathlib's quaternions as the subalgebra `⟨1, x₁, x₂, x₃⟩`. -/
def ofQuat {R : Type*} [CommRing R] (q : ℍ[R]) : Oct R := ⟨q.re, q.imI, q.imJ, q.imK, 0, 0, 0, 0⟩

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- The seven lines (0-based thesis indices), read off the `cross` formulas: `eᵢ × eⱼ = ±eₖ`. -/
def fanoLines : List (List (Fin 7)) :=
  [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- The imaginary unit `eᵢ`, `i : Fin 7`. -/
def eI (k : Fin 7) : Oct ℤ := Oct.e k.succ

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- The third point on the line through `i, j`. -/
def thirdPoint (i j : Fin 7) : Option (Fin 7) :=
  ((fanoLines.filter (fun l => i ∈ l ∧ j ∈ l)).head?).bind (fun l => l.find? (fun k => k ≠ i ∧ k ≠ j))

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

def lineSets : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- Unit octavians in **doubled** coordinates (the vector `u` stands for `u/2`): the multiplicative closure of `±eₖ` and
`½(1 + x₁ + x₂ + x₄)`. -/
def Omega : List (Oct ℤ) := [
  ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨-1, -1, -1, 0, -1, 0, 0, 0⟩, ⟨-1, -1, -1, 0, 1, 0, 0, 0⟩, ⟨-1, -1, 0, -1, 0, -1, 0, 0⟩,
  ⟨-1, -1, 0, -1, 0, 1, 0, 0⟩, ⟨-1, -1, 0, 0, 0, 0, -1, -1⟩, ⟨-1, -1, 0, 0, 0, 0, -1, 1⟩, ⟨-1, -1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, -1, 0, 0, 0, 0, 1, 1⟩, ⟨-1, -1, 0, 1, 0, -1, 0, 0⟩, ⟨-1, -1, 0, 1, 0, 1, 0, 0⟩, ⟨-1, -1, 1, 0, -1, 0, 0, 0⟩,
  ⟨-1, -1, 1, 0, 1, 0, 0, 0⟩, ⟨-1, 0, -1, -1, 0, 0, -1, 0⟩, ⟨-1, 0, -1, -1, 0, 0, 1, 0⟩, ⟨-1, 0, -1, 0, 0, -1, 0, -1⟩,
  ⟨-1, 0, -1, 0, 0, -1, 0, 1⟩, ⟨-1, 0, -1, 0, 0, 1, 0, -1⟩, ⟨-1, 0, -1, 0, 0, 1, 0, 1⟩, ⟨-1, 0, -1, 1, 0, 0, -1, 0⟩,
  ⟨-1, 0, -1, 1, 0, 0, 1, 0⟩, ⟨-1, 0, 0, -1, -1, 0, 0, -1⟩, ⟨-1, 0, 0, -1, -1, 0, 0, 1⟩, ⟨-1, 0, 0, -1, 1, 0, 0, -1⟩,
  ⟨-1, 0, 0, -1, 1, 0, 0, 1⟩, ⟨-1, 0, 0, 0, -1, -1, -1, 0⟩, ⟨-1, 0, 0, 0, -1, -1, 1, 0⟩, ⟨-1, 0, 0, 0, -1, 1, -1, 0⟩,
  ⟨-1, 0, 0, 0, -1, 1, 1, 0⟩, ⟨-1, 0, 0, 0, 1, -1, -1, 0⟩, ⟨-1, 0, 0, 0, 1, -1, 1, 0⟩, ⟨-1, 0, 0, 0, 1, 1, -1, 0⟩,
  ⟨-1, 0, 0, 0, 1, 1, 1, 0⟩, ⟨-1, 0, 0, 1, -1, 0, 0, -1⟩, ⟨-1, 0, 0, 1, -1, 0, 0, 1⟩, ⟨-1, 0, 0, 1, 1, 0, 0, -1⟩,
  ⟨-1, 0, 0, 1, 1, 0, 0, 1⟩, ⟨-1, 0, 1, -1, 0, 0, -1, 0⟩, ⟨-1, 0, 1, -1, 0, 0, 1, 0⟩, ⟨-1, 0, 1, 0, 0, -1, 0, -1⟩,
  ⟨-1, 0, 1, 0, 0, -1, 0, 1⟩, ⟨-1, 0, 1, 0, 0, 1, 0, -1⟩, ⟨-1, 0, 1, 0, 0, 1, 0, 1⟩, ⟨-1, 0, 1, 1, 0, 0, -1, 0⟩,
  ⟨-1, 0, 1, 1, 0, 0, 1, 0⟩, ⟨-1, 1, -1, 0, -1, 0, 0, 0⟩, ⟨-1, 1, -1, 0, 1, 0, 0, 0⟩, ⟨-1, 1, 0, -1, 0, -1, 0, 0⟩,
  ⟨-1, 1, 0, -1, 0, 1, 0, 0⟩, ⟨-1, 1, 0, 0, 0, 0, -1, -1⟩, ⟨-1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨-1, 1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, 1, 0, 0, 0, 0, 1, 1⟩, ⟨-1, 1, 0, 1, 0, -1, 0, 0⟩, ⟨-1, 1, 0, 1, 0, 1, 0, 0⟩, ⟨-1, 1, 1, 0, -1, 0, 0, 0⟩,
  ⟨-1, 1, 1, 0, 1, 0, 0, 0⟩, ⟨0, -2, 0, 0, 0, 0, 0, 0⟩, ⟨0, -1, -1, -1, 0, 0, 0, -1⟩, ⟨0, -1, -1, -1, 0, 0, 0, 1⟩,
  ⟨0, -1, -1, 0, 0, -1, -1, 0⟩, ⟨0, -1, -1, 0, 0, -1, 1, 0⟩, ⟨0, -1, -1, 0, 0, 1, -1, 0⟩, ⟨0, -1, -1, 0, 0, 1, 1, 0⟩,
  ⟨0, -1, -1, 1, 0, 0, 0, -1⟩, ⟨0, -1, -1, 1, 0, 0, 0, 1⟩, ⟨0, -1, 0, -1, -1, 0, -1, 0⟩, ⟨0, -1, 0, -1, -1, 0, 1, 0⟩,
  ⟨0, -1, 0, -1, 1, 0, -1, 0⟩, ⟨0, -1, 0, -1, 1, 0, 1, 0⟩, ⟨0, -1, 0, 0, -1, -1, 0, -1⟩, ⟨0, -1, 0, 0, -1, -1, 0, 1⟩,
  ⟨0, -1, 0, 0, -1, 1, 0, -1⟩, ⟨0, -1, 0, 0, -1, 1, 0, 1⟩, ⟨0, -1, 0, 0, 1, -1, 0, -1⟩, ⟨0, -1, 0, 0, 1, -1, 0, 1⟩,
  ⟨0, -1, 0, 0, 1, 1, 0, -1⟩, ⟨0, -1, 0, 0, 1, 1, 0, 1⟩, ⟨0, -1, 0, 1, -1, 0, -1, 0⟩, ⟨0, -1, 0, 1, -1, 0, 1, 0⟩,
  ⟨0, -1, 0, 1, 1, 0, -1, 0⟩, ⟨0, -1, 0, 1, 1, 0, 1, 0⟩, ⟨0, -1, 1, -1, 0, 0, 0, -1⟩, ⟨0, -1, 1, -1, 0, 0, 0, 1⟩,
  ⟨0, -1, 1, 0, 0, -1, -1, 0⟩, ⟨0, -1, 1, 0, 0, -1, 1, 0⟩, ⟨0, -1, 1, 0, 0, 1, -1, 0⟩, ⟨0, -1, 1, 0, 0, 1, 1, 0⟩,
  ⟨0, -1, 1, 1, 0, 0, 0, -1⟩, ⟨0, -1, 1, 1, 0, 0, 0, 1⟩, ⟨0, 0, -2, 0, 0, 0, 0, 0⟩, ⟨0, 0, -1, -1, -1, -1, 0, 0⟩,
  ⟨0, 0, -1, -1, -1, 1, 0, 0⟩, ⟨0, 0, -1, -1, 1, -1, 0, 0⟩, ⟨0, 0, -1, -1, 1, 1, 0, 0⟩, ⟨0, 0, -1, 0, -1, 0, -1, -1⟩,
  ⟨0, 0, -1, 0, -1, 0, -1, 1⟩, ⟨0, 0, -1, 0, -1, 0, 1, -1⟩, ⟨0, 0, -1, 0, -1, 0, 1, 1⟩, ⟨0, 0, -1, 0, 1, 0, -1, -1⟩,
  ⟨0, 0, -1, 0, 1, 0, -1, 1⟩, ⟨0, 0, -1, 0, 1, 0, 1, -1⟩, ⟨0, 0, -1, 0, 1, 0, 1, 1⟩, ⟨0, 0, -1, 1, -1, -1, 0, 0⟩,
  ⟨0, 0, -1, 1, -1, 1, 0, 0⟩, ⟨0, 0, -1, 1, 1, -1, 0, 0⟩, ⟨0, 0, -1, 1, 1, 1, 0, 0⟩, ⟨0, 0, 0, -2, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, -1, 0, -1, -1, -1⟩, ⟨0, 0, 0, -1, 0, -1, -1, 1⟩, ⟨0, 0, 0, -1, 0, -1, 1, -1⟩, ⟨0, 0, 0, -1, 0, -1, 1, 1⟩,
  ⟨0, 0, 0, -1, 0, 1, -1, -1⟩, ⟨0, 0, 0, -1, 0, 1, -1, 1⟩, ⟨0, 0, 0, -1, 0, 1, 1, -1⟩, ⟨0, 0, 0, -1, 0, 1, 1, 1⟩,
  ⟨0, 0, 0, 0, -2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, -2, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, -2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, -2⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 0, 0, 2, 0⟩, ⟨0, 0, 0, 0, 0, 2, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, -1, -1, -1⟩, ⟨0, 0, 0, 1, 0, -1, -1, 1⟩, ⟨0, 0, 0, 1, 0, -1, 1, -1⟩, ⟨0, 0, 0, 1, 0, -1, 1, 1⟩,
  ⟨0, 0, 0, 1, 0, 1, -1, -1⟩, ⟨0, 0, 0, 1, 0, 1, -1, 1⟩, ⟨0, 0, 0, 1, 0, 1, 1, -1⟩, ⟨0, 0, 0, 1, 0, 1, 1, 1⟩,
  ⟨0, 0, 0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, -1, -1, 0, 0⟩, ⟨0, 0, 1, -1, -1, 1, 0, 0⟩, ⟨0, 0, 1, -1, 1, -1, 0, 0⟩,
  ⟨0, 0, 1, -1, 1, 1, 0, 0⟩, ⟨0, 0, 1, 0, -1, 0, -1, -1⟩, ⟨0, 0, 1, 0, -1, 0, -1, 1⟩, ⟨0, 0, 1, 0, -1, 0, 1, -1⟩,
  ⟨0, 0, 1, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 1, 0, -1, -1⟩, ⟨0, 0, 1, 0, 1, 0, -1, 1⟩, ⟨0, 0, 1, 0, 1, 0, 1, -1⟩,
  ⟨0, 0, 1, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 1, -1, -1, 0, 0⟩, ⟨0, 0, 1, 1, -1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 1, -1, 0, 0⟩,
  ⟨0, 0, 1, 1, 1, 1, 0, 0⟩, ⟨0, 0, 2, 0, 0, 0, 0, 0⟩, ⟨0, 1, -1, -1, 0, 0, 0, -1⟩, ⟨0, 1, -1, -1, 0, 0, 0, 1⟩,
  ⟨0, 1, -1, 0, 0, -1, -1, 0⟩, ⟨0, 1, -1, 0, 0, -1, 1, 0⟩, ⟨0, 1, -1, 0, 0, 1, -1, 0⟩, ⟨0, 1, -1, 0, 0, 1, 1, 0⟩,
  ⟨0, 1, -1, 1, 0, 0, 0, -1⟩, ⟨0, 1, -1, 1, 0, 0, 0, 1⟩, ⟨0, 1, 0, -1, -1, 0, -1, 0⟩, ⟨0, 1, 0, -1, -1, 0, 1, 0⟩,
  ⟨0, 1, 0, -1, 1, 0, -1, 0⟩, ⟨0, 1, 0, -1, 1, 0, 1, 0⟩, ⟨0, 1, 0, 0, -1, -1, 0, -1⟩, ⟨0, 1, 0, 0, -1, -1, 0, 1⟩,
  ⟨0, 1, 0, 0, -1, 1, 0, -1⟩, ⟨0, 1, 0, 0, -1, 1, 0, 1⟩, ⟨0, 1, 0, 0, 1, -1, 0, -1⟩, ⟨0, 1, 0, 0, 1, -1, 0, 1⟩,
  ⟨0, 1, 0, 0, 1, 1, 0, -1⟩, ⟨0, 1, 0, 0, 1, 1, 0, 1⟩, ⟨0, 1, 0, 1, -1, 0, -1, 0⟩, ⟨0, 1, 0, 1, -1, 0, 1, 0⟩,
  ⟨0, 1, 0, 1, 1, 0, -1, 0⟩, ⟨0, 1, 0, 1, 1, 0, 1, 0⟩, ⟨0, 1, 1, -1, 0, 0, 0, -1⟩, ⟨0, 1, 1, -1, 0, 0, 0, 1⟩,
  ⟨0, 1, 1, 0, 0, -1, -1, 0⟩, ⟨0, 1, 1, 0, 0, -1, 1, 0⟩, ⟨0, 1, 1, 0, 0, 1, -1, 0⟩, ⟨0, 1, 1, 0, 0, 1, 1, 0⟩,
  ⟨0, 1, 1, 1, 0, 0, 0, -1⟩, ⟨0, 1, 1, 1, 0, 0, 0, 1⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨1, -1, -1, 0, -1, 0, 0, 0⟩,
  ⟨1, -1, -1, 0, 1, 0, 0, 0⟩, ⟨1, -1, 0, -1, 0, -1, 0, 0⟩, ⟨1, -1, 0, -1, 0, 1, 0, 0⟩, ⟨1, -1, 0, 0, 0, 0, -1, -1⟩,
  ⟨1, -1, 0, 0, 0, 0, -1, 1⟩, ⟨1, -1, 0, 0, 0, 0, 1, -1⟩, ⟨1, -1, 0, 0, 0, 0, 1, 1⟩, ⟨1, -1, 0, 1, 0, -1, 0, 0⟩,
  ⟨1, -1, 0, 1, 0, 1, 0, 0⟩, ⟨1, -1, 1, 0, -1, 0, 0, 0⟩, ⟨1, -1, 1, 0, 1, 0, 0, 0⟩, ⟨1, 0, -1, -1, 0, 0, -1, 0⟩,
  ⟨1, 0, -1, -1, 0, 0, 1, 0⟩, ⟨1, 0, -1, 0, 0, -1, 0, -1⟩, ⟨1, 0, -1, 0, 0, -1, 0, 1⟩, ⟨1, 0, -1, 0, 0, 1, 0, -1⟩,
  ⟨1, 0, -1, 0, 0, 1, 0, 1⟩, ⟨1, 0, -1, 1, 0, 0, -1, 0⟩, ⟨1, 0, -1, 1, 0, 0, 1, 0⟩, ⟨1, 0, 0, -1, -1, 0, 0, -1⟩,
  ⟨1, 0, 0, -1, -1, 0, 0, 1⟩, ⟨1, 0, 0, -1, 1, 0, 0, -1⟩, ⟨1, 0, 0, -1, 1, 0, 0, 1⟩, ⟨1, 0, 0, 0, -1, -1, -1, 0⟩,
  ⟨1, 0, 0, 0, -1, -1, 1, 0⟩, ⟨1, 0, 0, 0, -1, 1, -1, 0⟩, ⟨1, 0, 0, 0, -1, 1, 1, 0⟩, ⟨1, 0, 0, 0, 1, -1, -1, 0⟩,
  ⟨1, 0, 0, 0, 1, -1, 1, 0⟩, ⟨1, 0, 0, 0, 1, 1, -1, 0⟩, ⟨1, 0, 0, 0, 1, 1, 1, 0⟩, ⟨1, 0, 0, 1, -1, 0, 0, -1⟩,
  ⟨1, 0, 0, 1, -1, 0, 0, 1⟩, ⟨1, 0, 0, 1, 1, 0, 0, -1⟩, ⟨1, 0, 0, 1, 1, 0, 0, 1⟩, ⟨1, 0, 1, -1, 0, 0, -1, 0⟩,
  ⟨1, 0, 1, -1, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, -1, 0, -1⟩, ⟨1, 0, 1, 0, 0, -1, 0, 1⟩, ⟨1, 0, 1, 0, 0, 1, 0, -1⟩,
  ⟨1, 0, 1, 0, 0, 1, 0, 1⟩, ⟨1, 0, 1, 1, 0, 0, -1, 0⟩, ⟨1, 0, 1, 1, 0, 0, 1, 0⟩, ⟨1, 1, -1, 0, -1, 0, 0, 0⟩,
  ⟨1, 1, -1, 0, 1, 0, 0, 0⟩, ⟨1, 1, 0, -1, 0, -1, 0, 0⟩, ⟨1, 1, 0, -1, 0, 1, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0, -1, -1⟩,
  ⟨1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨1, 1, 0, 0, 0, 0, 1, -1⟩, ⟨1, 1, 0, 0, 0, 0, 1, 1⟩, ⟨1, 1, 0, 1, 0, -1, 0, 0⟩,
  ⟨1, 1, 0, 1, 0, 1, 0, 0⟩, ⟨1, 1, 1, 0, -1, 0, 0, 0⟩, ⟨1, 1, 1, 0, 1, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩]

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- Product of doubled vectors, halved: `(u/2)(v/2) = (uv/4) = ((uv/2)/2)`. -/
def halfMul (u v : Oct ℤ) : Option (Oct ℤ) :=
  let p := Oct.mul u v
  if p.x0 % 2 = 0 ∧ p.x1 % 2 = 0 ∧ p.x2 % 2 = 0 ∧ p.x3 % 2 = 0 ∧ p.x4 % 2 = 0 ∧ p.x5 % 2 = 0 ∧ p.x6 % 2 = 0 ∧
    p.x7 % 2 = 0 then
    some ⟨p.x0 / 2, p.x1 / 2, p.x2 / 2, p.x3 / 2, p.x4 / 2, p.x5 / 2, p.x6 / 2, p.x7 / 2⟩
  else none

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- Doubled pairings of `u` against all of `Ω`, halved. -/
def pairings (u : Oct ℤ) : List ℤ := Omega.map (fun v => Oct.dot u v / 2)

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- Support on the real axis plus a Fano line (`l` 0-based thesis indices ↦ coordinates `x₍ᵢ₊₁₎`). -/
def OnLine (l : List (Fin 7)) (u : Oct ℤ) : Bool :=
  (u.x1 = 0 || (0 : Fin 7) ∈ l) && (u.x2 = 0 || (1 : Fin 7) ∈ l) && (u.x3 = 0 || (2 : Fin 7) ∈ l) &&
  (u.x4 = 0 || (3 : Fin 7) ∈ l) && (u.x5 = 0 || (4 : Fin 7) ∈ l) && (u.x6 = 0 || (5 : Fin 7) ∈ l) &&
  (u.x7 = 0 || (6 : Fin 7) ∈ l)

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
  0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, -1;
  0, 0, 0, 0, 0, 0, -1, 2]

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

def cartanE8Inv : Matrix (Fin 8) (Fin 8) ℤ := !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
  10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4; 4, 6, 8, 12, 10, 8, 6, 3;
  2, 3, 4, 6, 5, 4, 3, 2]

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- The E₈ Coxeter element in the simple-root basis (verbatim from `GoldenFive`). -/
def coxE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, 0, 0, 0, 0, -1; 0, 0, 1, 0, 0, 0, 0, -1; 1, 1, 0, 0, 0, 0, 0, -1;
  0, 1, 1, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0, -1;
  0, 0, 0, 0, 0, 0, 1, -1]

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

def Oct.toVec (x : Oct ℤ) : Fin 8 → ℤ := ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

def Oct.ofVec (v : Fin 8 → ℤ) : Oct ℤ := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- Simple roots: eight unit octavians (doubled) with Gram matrix `2 · cartanE8`. -/
def simpleRoots : Fin 8 → Oct ℤ := ![
  ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, -2, 0, 0, 0, 0, 0, 0⟩,
  ⟨1, 0, -1, -1, 0, 0, -1, 0⟩,
  ⟨0, 1, 0, 1, -1, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 1, -1, -1, -1, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, -1, -1, -1⟩]

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- Coordinates of `u` in the simple-root basis: `A⁻¹ (⟨bᵢ, u⟩)ᵢ`. -/
def coords (u : Oct ℤ) : Fin 8 → ℤ := cartanE8Inv *ᵥ (fun i => Oct.dot (simpleRoots i) u / 2)

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

def fromCoords (c : Fin 8 → ℤ) : Oct ℤ := Oct.ofVec (fun j => ∑ i, c i * (simpleRoots i).toVec j)

end

end RH.Connect.Octavians

namespace RH.Connect.Octavians

section
open Matrix

/-- The Coxeter element acting on `Ω`. -/
def coxAct (u : Oct ℤ) : Oct ℤ := fromCoords (coxE8 *ᵥ coords u)

end

end RH.Connect.Octavians
