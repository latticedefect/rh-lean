-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/PendantDisc.lean@591b577 (namespace RH.Thesis.Ricci) :: RH.Thesis.Ricci.deg4_disc
-- (intake copy intake/raw/plans_2026-10-31/ricci/PendantDisc.lean; laid out at the pin as module Plans.Oct31.PendantDisc = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_deg4_disc
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.SetLike.Basic

namespace RH.Thesis.Ricci

section

@[blueprint "thm:thesis-ricci-deg4-disc"]
theorem deg4_disc (t : ℤ) (h : t ^ 2 < 16) : t ^ 2 - 16 ∈ ({-16, -15, -12, -7} : Finset ℤ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_deg4_disc.solution

end

end RH.Thesis.Ricci
