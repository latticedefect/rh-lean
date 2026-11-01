-- GENERATED definitions from intake/raw/plans_2026-11-01/ricci_brandt/BrandtData.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md) :: ClassicalRH.BrandtData.eichlerWeights, ClassicalRH.BrandtData.D167
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/BrandtData.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.BrandtData = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Defs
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

namespace RH.Thesis.BrandtData

section
open Matrix

/-- Eichler / monodromy weights `w : Fin 15 → ℤ` at level 167, class order
    matching `B167`. Source: `sage/_out/68_brandt_theta_degree_form.json`,
    `data.monodromy_weights`. -/
def eichlerWeights : Fin 15 → ℤ :=
  ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1]

end

end RH.Thesis.BrandtData

namespace RH.Thesis.BrandtData

section
open Matrix

/-- `D167 = diag(w)`, the Eichler-weight diagonal matrix. -/
def D167 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.diagonal eichlerWeights

end

end RH.Thesis.BrandtData
