-- GENERATED definitions from intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean@b3115e30 (whole file; commit b3115e30, plans 2026-11-08/kerr superradiance: ModeMap) :: RH.KerrModeMap.omega
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean; laid out at the pin as module Plans.Nov08.KerrModeMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

namespace RH.KerrModeMap

section
open Complex

/-- The mode frequency of a strip point: `ω(ρ) = −i(ρ − ½)`. -/
noncomputable def omega (ρ : ℂ) : ℂ := -I * (ρ - 1 / 2)

end

end RH.KerrModeMap
