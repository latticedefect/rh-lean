-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_flt/Cert83.lean@ccc75e8 (whole file; namespace RH.Thesis.Cert83) :: RH.Thesis.Cert83.brandt, RH.Thesis.Cert83.mass, RH.Thesis.Cert83.instFactPrimeOfNatNat_plans, RH.Thesis.Cert83.instFactForallNeZModOfNatNatHPowHAddNegHMul_plans, RH.Thesis.Cert83.FP, RH.Thesis.Cert83.ssJ
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Cert83.lean; laid out at the pin as module Plans.Nov01.Cert83 = config preamble + the copy).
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
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Basic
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
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace RH.Thesis.Cert83

section

/-- `B₂(83)`, Sage's `BrandtModule(83).hecke_matrix(2)`, rows ordered as `ssJ`. -/
def brandt : Matrix (Fin 8) (Fin 8) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0;
  1, 0, 1, 1, 0, 0, 0, 0;
  0, 1, 0, 1, 1, 0, 0, 0;
  0, 1, 1, 0, 1, 0, 0, 0;
  0, 0, 1, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 0, 1, 1;
  0, 0, 0, 0, 0, 1, 2, 0;
  0, 0, 0, 0, 0, 3, 0, 0]

end

end RH.Thesis.Cert83

namespace RH.Thesis.Cert83

section

/-- Eichler weights `12/|Aut(E)|`. -/
def mass : Fin 8 → ℤ := ![3, 6, 6, 6, 6, 6, 6, 2]

end

end RH.Thesis.Cert83

namespace RH.Thesis.Cert83

section
open Polynomial ModularCurve Finset

instance : Fact (Nat.Prime 83) := ⟨by norm_num⟩

end

end RH.Thesis.Cert83

namespace RH.Thesis.Cert83

section
open Polynomial ModularCurve Finset

/-- `−1` is not a square mod 83, so `𝔽₈₃[i]` is a field (Mathlib's `QuadraticAlgebra` instance). -/
instance : Fact (∀ r : ZMod 83, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide +kernel⟩

end

end RH.Thesis.Cert83

namespace RH.Thesis.Cert83

section
open Polynomial ModularCurve Finset

/-- `𝔽₈₃[i]`, `i² = −1`: a computable model of `𝔽₈₃²`. -/
abbrev FP := QuadraticAlgebra (ZMod 83) (-1) 0

end

end RH.Thesis.Cert83

namespace RH.Thesis.Cert83

section
open Polynomial ModularCurve Finset

/-- The 8 supersingular `j`-invariants mod 83, as `⟨a, b⟩ = a + b·i`, in the row order of `brandt`. -/
def ssJ : Fin 8 → FP := ![⟨68, 0⟩, ⟨67, 0⟩, ⟨38, 66⟩, ⟨38, 17⟩, ⟨17, 0⟩, ⟨50, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩]

end

end RH.Thesis.Cert83
