-- GENERATED definitions from intake/raw/plans_2026-11-01/ricci_brandt/DelignePSD167.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md) :: ClassicalRH.DelignePSD167.B167R, ClassicalRH.DelignePSD167.D167R, ClassicalRH.DelignePSD167.M167R
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/DelignePSD167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.DelignePSD167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Brandt167
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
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

namespace RH.Thesis.DelignePSD167

noncomputable section
open Matrix

/-- `B167` cast to ℝ. -/
def B167R : Matrix (Fin 15) (Fin 15) ℝ := BrandtData.B167.map (Int.cast : ℤ → ℝ)

end

end RH.Thesis.DelignePSD167

namespace RH.Thesis.DelignePSD167

noncomputable section
open Matrix

/-- `D167` (Eichler weight diagonal) cast to ℝ. -/
def D167R : Matrix (Fin 15) (Fin 15) ℝ := BrandtData.D167.map (Int.cast : ℤ → ℝ)

end

end RH.Thesis.DelignePSD167

namespace RH.Thesis.DelignePSD167

noncomputable section
open Matrix

/-- **`M167` over ℝ — the concrete Eichler-symmetrized Brandt object.**
    This, NOT `3•I − B` for arbitrary `B`, is what the Deligne/Ramanujan bound
    is actually a statement about.

    -- restated 2026-07-01 (audit W0): was ∀-B, false; now concrete instance. -/
def M167R : Matrix (Fin 15) (Fin 15) ℝ := (3 : ℝ) • D167R - B167R * D167R

end

end RH.Thesis.DelignePSD167
