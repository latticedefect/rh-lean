-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_flt/Cert41.lean@ccc75e8 (whole file; namespace RH.Thesis.Cert41) :: RH.Thesis.Cert41.brandt, RH.Thesis.Cert41.mass, RH.Thesis.Cert41.instFactPrimeOfNatNat_plans, RH.Thesis.Cert41.FP, RH.Thesis.Cert41.ssJ
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Cert41.lean; laid out at the pin as module Plans.Nov01.Cert41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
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

namespace RH.Thesis.Cert41

section

/-- `B₂(41)`, Sage's `BrandtModule(41).hecke_matrix(2)`, rows ordered as `ssJ`. -/
def brandt : Matrix (Fin 4) (Fin 4) ℤ := !![0, 3, 0, 0;
  1, 0, 2, 0;
  0, 2, 0, 1;
  0, 0, 1, 2]

end

end RH.Thesis.Cert41

namespace RH.Thesis.Cert41

section

/-- Eichler weights `12/|Aut(E)|`. -/
def mass : Fin 4 → ℤ := ![2, 6, 6, 6]

end

end RH.Thesis.Cert41

namespace RH.Thesis.Cert41

section
open Polynomial ModularCurve Finset

instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩

end

end RH.Thesis.Cert41

namespace RH.Thesis.Cert41

section
open Polynomial ModularCurve Finset

/-- All four supersingular `j` mod 41 lie in `𝔽₄₁` (Ogg's prime). -/
abbrev FP := ZMod 41

end

end RH.Thesis.Cert41

namespace RH.Thesis.Cert41

section
open Polynomial ModularCurve Finset

/-- The 4 supersingular `j`-invariants mod 41, in the row order of `brandt`. -/
def ssJ : Fin 4 → FP := ![0, 3, 32, 28]

end

end RH.Thesis.Cert41
