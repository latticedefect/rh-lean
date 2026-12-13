-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean@f555487d8 (whole file; commit f555487d8, plans 2026-11-22/hecke touch: ErgoBand) :: RH.ErgoBand.line_iff_real_angle
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean; laid out at the pin as module Plans.Nov22.ErgoBand = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ErgoBand_line_iff_real_angle
import Definitions.Def_U64_ErgoBand
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.ErgoBand

section
open YangMills RH.TouchStep

/-- **The critical line is the real angles**: `Re s = ½` iff the Hecke angle's imaginary part is `0`. -/
@[blueprint "thm:rh-ergoband-line-iff-real-angle"]
theorem line_iff_real_angle {q : ℕ} (hq : 1 < q) (σ : ℝ) : imAngle q σ = 0 ↔ σ = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_ErgoBand_line_iff_real_angle.solution

end

end RH.ErgoBand
