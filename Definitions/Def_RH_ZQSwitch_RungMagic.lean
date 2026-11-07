-- GENERATED definitions from intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean@1241520b (whole file; commit 1241520b, each rung of widen_core as one pointwise certificate for the kernel) :: RH.ZQSwitch.Rung.RungMagic.rec, RH.ZQSwitch.Rung.RungMagic.noConfusion, RH.ZQSwitch.Rung.RungMagic.casesOn, RH.ZQSwitch.Rung.RungMagic, RH.ZQSwitch.Rung.RungMagic.mk, RH.ZQSwitch.Rung.RungMagic.mk.noConfusion, RH.ZQSwitch.Rung.RungMagic.c
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean; laid out at the pin as module Plans.Nov07.RungMagic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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

namespace RH.ZQSwitch.Rung

section
open MeasureTheory RH.Hammer.WeilCohnElkies

/-- **A rung certificate at `n`**: cosines at frequencies `≥ log(n+1)` and a multiple `c` of the photon kernel at the new length `log(n+1)` making the level-`n` kernel `K_n` pointwise `≥ 0` on `τ > 0`. The new prime `n + 1` does not appear. -/
structure RungMagic (n : ℕ) where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  farS : ∀ j, Real.log ((n : ℝ) + 1) ≤ s j
  c : ℝ
  lift : ∀ τ, 0 < τ →
    0 ≤ Kx (n : ℝ) τ + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log ((n : ℝ) + 1)) τ

end

end RH.ZQSwitch.Rung
