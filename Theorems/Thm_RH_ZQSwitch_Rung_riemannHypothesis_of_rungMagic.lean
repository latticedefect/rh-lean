-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean@1241520b (whole file; commit 1241520b, each rung of widen_core as one pointwise certificate for the kernel) :: RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean; laid out at the pin as module Plans.Nov07.RungMagic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_Rung_riemannHypothesis_of_rungMagic
import Definitions.Def_RH_ZQSwitch_RungMagic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.ZQSwitch.Rung

section
open MeasureTheory RH.Hammer.WeilCohnElkies

/-- **RH from one pointwise certificate per rung.** If every `n ≥ 2` has a rung certificate, Mathlib's `RiemannHypothesis` holds. Each certificate is a pointwise inequality for the old kernel `K_n` with cosines at frequencies `≥ log(n+1)` and the photon kernel at `log(n+1)`. Proof path: riemannHypothesis_of_widen_core (through widen_core) — one rung certificate per n ≥ 2 supplies widen_core at every rung. -/
@[blueprint "thm:rh-zqswitch-rung-riemannhypothesis-of-rungmagic"]
theorem riemannHypothesis_of_rungMagic (H : ∀ n : ℕ, 2 ≤ n → Nonempty (RungMagic n)) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_Rung_riemannHypothesis_of_rungMagic.solution

end

end RH.ZQSwitch.Rung
