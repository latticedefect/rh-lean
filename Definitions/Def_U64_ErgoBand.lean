-- GENERATED definitions from intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean@f555487d8 (whole file; commit f555487d8, plans 2026-11-22/hecke touch: ErgoBand) :: RH.ErgoBand.imAngle
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean; laid out at the pin as module Plans.Nov22.ErgoBand = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

namespace RH.ErgoBand

section
-- (open of namespaces absent from this bundle removed)

/-- The imaginary part of the Hecke angle of `Re s = σ` at `q`: `(σ − ½) log q`. -/
noncomputable def imAngle (q : ℕ) (σ : ℝ) : ℝ := (σ - 1 / 2) * Real.log q

end

end RH.ErgoBand
