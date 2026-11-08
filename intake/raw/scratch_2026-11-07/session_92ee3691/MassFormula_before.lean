-- GENERATED definitions from intake/raw/plans_2026-11-01/packing/MassFormula.lean@3fa75e06 (whole file; commit 3fa75e06, Eichler mass formula at 41/83/167) :: RH.Thesis.PackingMass.brandt41, RH.Thesis.PackingMass.mass41, RH.Thesis.PackingMass.aut41, RH.Thesis.PackingMass.frob41, RH.Thesis.PackingMass.brandt83, RH.Thesis.PackingMass.mass83, RH.Thesis.PackingMass.aut83, RH.Thesis.PackingMass.frob83, RH.Thesis.PackingMass.aut167, RH.Thesis.PackingMass.swappedPairs, RH.Thesis.PackingMass.monsterPrimes
-- (intake copy intake/raw/plans_2026-11-01/packing/MassFormula.lean; laid out at the pin as module Plans.Nov01.MassFormula = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Cert41
import Definitions.Def_RH_Thesis_Cert83
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Basic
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

namespace RH.Thesis.PackingMass

section
open Matrix

abbrev brandt41 := RH.Thesis.Cert41.brandt

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

abbrev mass41 := RH.Thesis.Cert41.mass

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

/-- `|Aut(E_i)|` at p = 41 (j = 0 has 6, the other three have 2). -/
def aut41 : Fin 4 → ℕ := ![6, 2, 2, 2]

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

/-- Frobenius `j ↦ j⁴¹` is the identity: all four supersingular `j` lie in `𝔽₄₁`. -/
def frob41 : Equiv.Perm (Fin 4) := 1

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

abbrev brandt83 := RH.Thesis.Cert83.brandt

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

abbrev mass83 := RH.Thesis.Cert83.mass

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

/-- `|Aut(E_i)|` at p = 83 (j = 1728 has 4, j = 0 has 6, the other six have 2). -/
def aut83 : Fin 8 → ℕ := ![4, 2, 2, 2, 2, 2, 2, 6]

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

/-- Frobenius on the supersingular `j`'s of 83: the swap of the two non-`𝔽₈₃` ones (`Cert83.frob83`). -/
def frob83 : Equiv.Perm (Fin 8) := Equiv.swap 2 3

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

open RH.Thesis.Ramanujan167 in
/-- `|Aut(E_i)|` at p = 167 (j = 1728 has 4, j = 0 has 6, the other thirteen have 2). -/
def aut167 : Fin 15 → ℕ := ![4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2]

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

/-- Number of 2-cycles of an involution on `Fin n`: moved points over two. -/
def swappedPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => σ i ≠ i).card / 2

end

end RH.Thesis.PackingMass

namespace RH.Thesis.PackingMass

section
open Matrix

/-- The 15 primes dividing `|Monster|` (= the supersingular primes), as recorded data. -/
def monsterPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

end

end RH.Thesis.PackingMass
