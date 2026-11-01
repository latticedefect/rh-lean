-- GENERATED definitions from intake/raw/plans_2026-11-01/flt167/Brandt167Isogeny.lean@864e3fa (whole file; namespace RH.Thesis.FLT167; brandt167 = the frozen RH.Thesis.Ramanujan167.brandt167 by the recorded source patches) :: RH.Thesis.FLT167.instFactPrimeOfNatNat_plans, RH.Thesis.FLT167.instFactForallNeZModOfNatNatHPowHAddNegHMul_plans, RH.Thesis.FLT167.F167, RH.Thesis.FLT167.ssJ, RH.Thesis.FLT167.isoNbr
-- (intake copy intake/raw/plans_2026-11-01/flt167/Brandt167Isogeny.lean; laid out at the pin as module Plans.Nov01.Brandt167Isogeny = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic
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
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset

instance : Fact (Nat.Prime 167) := ⟨by norm_num⟩

end

end RH.Thesis.FLT167

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset

/-- `−1` is not a square mod 167, so `𝔽₁₆₇[i]` is a field (Mathlib's `QuadraticAlgebra` instance). -/
instance : Fact (∀ r : ZMod 167, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide +kernel⟩

end

end RH.Thesis.FLT167

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset

/-- `𝔽₁₆₇[i]`, `i² = −1`: a computable model of `𝔽₁₆₇²`. -/
abbrev F167 := QuadraticAlgebra (ZMod 167) (-1) 0

end

end RH.Thesis.FLT167

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset

/-- The 15 supersingular `j`-invariants mod 167, as `⟨a, b⟩ = a + b·i`, in the row order of `brandt167`. -/
def ssJ : Fin 15 → F167 := ![⟨58, 0⟩, ⟨89, 0⟩, ⟨59, 0⟩, ⟨131, 0⟩, ⟨88, 22⟩, ⟨30, 0⟩, ⟨88, 145⟩, ⟨79, 140⟩,
  ⟨79, 27⟩, ⟨112, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨132, 0⟩, ⟨27, 0⟩, ⟨151, 0⟩]

end

end RH.Thesis.FLT167

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset

/-- The three `Φ₂`-neighbours of `ssJ i`, with multiplicity, as indices. -/
def isoNbr : Fin 15 → Fin 3 → Fin 15 := ![![0, 1, 1], ![0, 2, 3], ![1, 9, 11], ![1, 4, 6], ![3, 5, 8],
  ![4, 6, 10], ![3, 5, 7], ![6, 8, 13], ![4, 7, 13], ![2, 10, 12], ![5, 9, 14], ![2, 2, 2], ![9, 12, 12],
  ![7, 8, 14], ![10, 13, 14]]

end

end RH.Thesis.FLT167
