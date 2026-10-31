-- GENERATED statement from intake/raw/plans_2026-10-31/transfer/Transfer.lean@3803807 (namespace RH.Thesis.Transfer) :: RH.Thesis.Transfer.pfLevel_mono
-- (intake copy intake/raw/plans_2026-10-31/transfer/Transfer.lean; laid out at the pin as module Plans.Oct31.Transfer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Transfer_pfLevel_mono
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Transfer

open RH.Thesis

/-- **Downward transfer is free.** -/
@[blueprint "thm:thesis-transfer-pflevel-mono"]
theorem pfLevel_mono {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevel x) : PFLevel y := by p2m_exact_reverting @P2MW.S_RH_Thesis_Transfer_pfLevel_mono.solution

end RH.Thesis.Transfer
