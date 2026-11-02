-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadderLow.lean@c1198115 (whole file except the chunks of the pasted duplicates (config spans); commit c1198115, the D = 2 rung) :: RH.Plans.DLadder.Low.grh_strip_of_d2_lines
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderLow.lean; laid out at the pin as module Plans.Nov02.DLadderLow = config preamble + lines 1-618, 649-649, 655-655, 673-673, 690-690, 719-725, 728-738, 740-864, 868-894, 899-899, 904-904, 914-914, 917-967, 975-975, 978-978, 984-1405 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_Low_grh_strip_of_d2_lines
import Definitions.Def_RH_DLadderLow
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DLadder.Low

section
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **Conversely**, if every zero of the `D = 2` spectrum in the strip has `Re s = 1`, then GRH holds in the
critical strip for both `ζ` and `L(χ₋₄)`: every zero has `Re ρ = ½`. -/
@[blueprint "thm:rh-dladder-low-grh-strip-of-d2-lines"]
theorem grh_strip_of_d2_lines
    (hlines : ∀ s : ℂ, 0 < s.re → s.re < 2 →
      mellin (fun u => ((P2reg u : ℝ) : ℂ)) s = 0 → s.re = 1) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiC ρ = 0 → ρ.re = 1 / 2) := by p2m_exact_reverting @P2MW.S_RH_DLadder_Low_grh_strip_of_d2_lines.solution

end

end RH.DLadder.Low
