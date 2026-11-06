-- GENERATED definitions from intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean@3fa75e06 (whole file; commit 3fa75e06, the primon ferromagnet) :: RHClose.PrimonFerromagnet.primeFugacity, RHClose.PrimonFerromagnet.primonZ
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonFerromagnet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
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

namespace RH.Ruelle.PrimonFerromagnet

noncomputable section
open Complex RH.Ruelle.NSpinFull

/-- The normalized prime fugacities `ẑ_i = p_i^{½ - s}`. -/
def primeFugacity {n : ℕ} (p : Fin n → ℝ) (s : ℂ) : Fin n → ℂ :=
  fun i => (p i : ℂ) ^ ((1 / 2 : ℂ) - s)

end

end RH.Ruelle.PrimonFerromagnet

namespace RH.Ruelle.PrimonFerromagnet

noncomputable section
open Complex RH.Ruelle.NSpinFull

/-- The prime-fugacity ferromagnet. -/
def primonZ (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (p : Fin n → ℝ) (s : ℂ) : ℂ :=
  isingZ n J β (primeFugacity p s)

end

end RH.Ruelle.PrimonFerromagnet
