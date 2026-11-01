-- GENERATED definitions from intake/raw/plans_2026-11-01/golden5/GoldenFive.lean@12f9622 (whole file; namespace RH.Thesis.GoldenFive) :: RH.Thesis.GoldenFive.coxE8, RH.Thesis.GoldenFive.goldE8, RH.Thesis.GoldenFive.brandt167, RH.Thesis.GoldenFive.gold1, RH.Thesis.GoldenFive.gold2
-- (intake copy intake/raw/plans_2026-11-01/golden5/GoldenFive.lean; laid out at the pin as module Plans.Nov01.GoldenFive = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Mathlib.Data.Fin.VecNotation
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

namespace RH.Thesis.GoldenFive

section
open Matrix

/-- The E₈ Coxeter element in the simple-root basis (product of the eight simple reflections). -/
def coxE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, 0, 0, 0, 0, -1; 0, 0, 1, 0, 0, 0, 0, -1; 1, 1, 0, 0, 0, 0, 0, -1;
  0, 1, 1, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0, -1;
  0, 0, 0, 0, 0, 0, 1, -1]

end

end RH.Thesis.GoldenFive

namespace RH.Thesis.GoldenFive

section
open Matrix

/-- `C⁶ + C⁻⁶ = C⁶ + C²⁴`, the golden operator on E₈. -/
def goldE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 1, -1, 0, 0; 0, -1, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, -1, 0;
  0, 0, 0, 0, 1, 0, 0, -1; 0, -1, 0, 1, 0, 0, 0, 0; -1, -1, 0, 1, 1, -1, 0, 0; 0, -1, -1, 1, 1, 0, -1, 0;
  0, -1, 0, 0, 1, 0, 0, -1]

end

end RH.Thesis.GoldenFive

namespace RH.Thesis.GoldenFive

section
open Matrix

/-- The Brandt matrix `B₂(167)` (`BrandtModule(167).hecke_matrix(2)`). -/
def brandt167 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

end

end RH.Thesis.GoldenFive

namespace RH.Thesis.GoldenFive

section
open Matrix

def gold1 : Fin 15 → ℤ := ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]

end

end RH.Thesis.GoldenFive

namespace RH.Thesis.GoldenFive

section
open Matrix

def gold2 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

end

end RH.Thesis.GoldenFive
