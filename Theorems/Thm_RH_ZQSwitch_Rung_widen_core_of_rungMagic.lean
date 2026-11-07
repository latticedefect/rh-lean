-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean@1241520b (whole file; commit 1241520b, each rung of widen_core as one pointwise certificate for the kernel) :: RH.ZQSwitch.Rung.widen_core_of_rungMagic
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean; laid out at the pin as module Plans.Nov07.RungMagic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_Rung_widen_core_of_rungMagic
import Definitions.Def_RH_ZQSwitch_RungMagic
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.Rung

section
open MeasureTheory RH.Thesis RH.Hammer.WeilCohnElkies

/-- A rung certificate at `n ≥ 2` gives `widen_core` at `n`. Proof path: riemannHypothesis_of_widen_core (through widen_core) — a rung certificate supplies widen_core at n. -/
@[blueprint "thm:rh-zqswitch-rung-widen-core-of-rungmagic"]
theorem widen_core_of_rungMagic {n : ℕ} (hn : 2 ≤ n) (C : RungMagic n) :
    ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_Rung_widen_core_of_rungMagic.solution

end

end RH.ZQSwitch.Rung
