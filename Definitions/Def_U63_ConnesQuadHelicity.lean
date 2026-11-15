-- GENERATED definitions from intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean@1ca0fef8 (whole file; commit 1ca0fef8, plans 2026-11-08/connes quadratic: Helicity) :: RH.Helicity.helicity
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean; laid out at the pin as module Plans.Nov08.ConnesQuadHelicity = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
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

namespace RH.Helicity

section
open Complex

/-- The helicity of `ρ`: the spin `Re ρ − ½` times the direction `Im ρ`. -/
noncomputable def helicity (ρ : ℂ) : ℝ := (ρ.re - 1 / 2) * ρ.im

end

end RH.Helicity
