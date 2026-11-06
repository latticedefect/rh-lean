-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.coxE8, RH.Connect.E8Arithmetic.goldE8, RH.Connect.E8Arithmetic.cartanE8, RH.Connect.E8Arithmetic.cartanE8Inv, RH.Connect.E8Arithmetic.e8Exponents, RH.Connect.E8Arithmetic.h4Exponents, RH.Connect.E8Arithmetic.cartanOfEdges, RH.Connect.E8Arithmetic.d4Aff, RH.Connect.E8Arithmetic.d4Marks, RH.Connect.E8Arithmetic.e6Aff, RH.Connect.E8Arithmetic.e6Marks, RH.Connect.E8Arithmetic.e7Aff, RH.Connect.E8Arithmetic.e7Marks, RH.Connect.E8Arithmetic.e8Aff, RH.Connect.E8Arithmetic.e8Marks
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs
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

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- The E₈ Coxeter element in the simple-root basis (verbatim from `GoldenFive`). -/
def coxE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, 0, 0, 0, 0, -1; 0, 0, 1, 0, 0, 0, 0, -1; 1, 1, 0, 0, 0, 0, 0, -1;
  0, 1, 1, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0, -1;
  0, 0, 0, 0, 0, 0, 1, -1]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- `C⁶ + C⁻⁶ = C⁶ + C²⁴` (verbatim from `GoldenFive`). -/
def goldE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 1, -1, 0, 0; 0, -1, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, -1, 0;
  0, 0, 0, 0, 1, 0, 0, -1; 0, -1, 0, 1, 0, 0, 0, 0; -1, -1, 0, 1, 1, -1, 0, 0; 0, -1, -1, 1, 1, 0, -1, 0;
  0, -1, 0, 0, 1, 0, 0, -1]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- The E₈ Cartan matrix in the basis in which `coxE8` is a product of simple reflections: the Dynkin diagram has the chain
`0 – 2 – 3 – 4 – 5 – 6 – 7` with `1` attached to `3` (arms of length 2, 1, 4 at the branch node 3). -/
def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
  0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, -1;
  0, 0, 0, 0, 0, 0, -1, 2]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- `cartanE8` is unimodular: an explicit integral inverse. -/
def cartanE8Inv : Matrix (Fin 8) (Fin 8) ℤ := !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
  10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4; 4, 6, 8, 12, 10, 8, 6, 3;
  2, 3, 4, 6, 5, 4, 3, 2]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- The exponent set. -/
def e8Exponents : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def h4Exponents : Finset ℕ := {1, 11, 19, 29}

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- Cartan matrix of a simply-laced graph on `Fin n` given by an edge list. -/
def cartanOfEdges (n : ℕ) (edges : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 2 else if ((i : ℕ), (j : ℕ)) ∈ edges ∨ ((j : ℕ), (i : ℕ)) ∈ edges then -1 else 0

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def d4Aff : Matrix (Fin 5) (Fin 5) ℤ := cartanOfEdges 5 [(0, 1), (0, 2), (0, 3), (0, 4)]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def d4Marks : Fin 5 → ℤ := ![2, 1, 1, 1, 1]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def e6Aff : Matrix (Fin 7) (Fin 7) ℤ := cartanOfEdges 7 [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def e6Marks : Fin 7 → ℤ := ![3, 2, 1, 2, 1, 2, 1]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def e7Aff : Matrix (Fin 8) (Fin 8) ℤ := cartanOfEdges 8 [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def e7Marks : Fin 8 → ℤ := ![4, 2, 3, 2, 1, 3, 2, 1]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def e8Aff : Matrix (Fin 9) (Fin 9) ℤ :=
  cartanOfEdges 9 [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

end

end RH.Connect.E8Arithmetic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

def e8Marks : Fin 9 → ℤ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]

end

end RH.Connect.E8Arithmetic
