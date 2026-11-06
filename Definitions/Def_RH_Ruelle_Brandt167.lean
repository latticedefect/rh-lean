-- GENERATED definitions from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph) :: ClassicalRH.LeeYang.Brandt167.J167, ClassicalRH.LeeYang.Brandt167.isingZ_diag, ClassicalRH.LeeYang.Brandt167.isingWeight
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Brandt167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Brandt167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Ruelle_BrandtData
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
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

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex RH.Ruelle.NSpinFull RH.Ruelle.BrandtData

/-- The symmetrized, normalized Brandt coupling: `J167 i j = (B167 i j + B167 j i) / 6`.
    Nonnegative (Eichler: `B167` entries ≥ 0), symmetric by construction, and ≤ 1 since no
    off-diagonal pair of entries in `B167` sums past 6 (checked over all 225 entries). -/
def J167 (i j : Fin 15) : ℝ := ((B167 i j + B167 j i : ℤ) : ℝ) / 6

end

end RH.Ruelle.Brandt167

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex RH.Ruelle.NSpinFull RH.Ruelle.BrandtData

/-- The diagonal specialization of `isingZ`: every spin shares the same fugacity `z`. -/
def isingZ_diag (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (z : ℂ) : ℂ :=
  isingZ n J β (fun _ => z)

end

end RH.Ruelle.Brandt167

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex RH.Ruelle.NSpinFull RH.Ruelle.BrandtData

/-- The `Finset (Fin n)` weight underlying `isingZ`, as a standalone real-valued function
    (matches the summand of `isingZ`'s definition exactly). -/
def isingWeight (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (S : Finset (Fin n)) : ℝ :=
  Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))

end

end RH.Ruelle.Brandt167
