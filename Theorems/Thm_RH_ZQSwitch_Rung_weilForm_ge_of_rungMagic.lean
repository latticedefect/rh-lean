-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean@1241520b (whole file; commit 1241520b, each rung of widen_core as one pointwise certificate for the kernel) :: RH.ZQSwitch.Rung.weilForm_ge_of_rungMagic
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean; laid out at the pin as module Plans.Nov07.RungMagic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_Rung_weilForm_ge_of_rungMagic
import Definitions.Def_RH_ZQSwitch_RungMagic
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.Rung

section
open MeasureTheory RH.Thesis RH.Hammer.WeilCohnElkies

/-- A rung certificate at `n ≥ 2` gives `weilForm n g ≥ (2 − c) M₀(g)²` on every level-`(n+1)` window: the new prime's cosine sits at the endpoint and reads nothing, the certificate's cosines read nothing, the photon kernel reads the pole. Proof path: riemannHypothesis_of_widen_core (through widen_core) — a rung certificate bounds weilForm n below by (2 − c)M₀² on level-(n+1) windows. -/
@[blueprint "thm:rh-zqswitch-rung-weilform-ge-of-rungmagic"]
theorem weilForm_ge_of_rungMagic {n : ℕ} (hn : 2 ≤ n) (C : RungMagic n) {g : ℝ → ℝ}
    (hg : IsWindow ((n : ℝ) + 1) g) : (2 - C.c) * poleMoment g ^ 2 ≤ weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_Rung_weilForm_ge_of_rungMagic.solution

end

end RH.ZQSwitch.Rung
