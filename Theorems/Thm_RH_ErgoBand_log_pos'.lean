-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean@f555487d8 (whole file; commit f555487d8, plans 2026-11-22/hecke touch: ErgoBand) :: RH.ErgoBand.log_pos'
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean; laid out at the pin as module Plans.Nov22.ErgoBand = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ErgoBand_log_pos'
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.ErgoBand

section
open YangMills RH.TouchStep

@[blueprint "thm:rh-ergoband-log-pos"]
theorem log_pos' {q : ℕ} (hq : 1 < q) : 0 < Real.log q := by p2m_exact_reverting @P2MW.S_RH_ErgoBand_log_pos'.solution

end

end RH.ErgoBand
