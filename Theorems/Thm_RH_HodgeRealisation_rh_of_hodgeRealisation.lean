-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean@640650dc (whole file except the chunks of the pasted duplicates (config spans); commit 640650dc, the Hodge realisation, its rank obstruction and converse) :: RH.Plans.HodgeRealisation.rh_of_hodgeRealisation
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean; laid out at the pin as module Plans.Nov02.HodgeRealisation = config preamble + lines 1-64, 68-549 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HodgeRealisation_rh_of_hodgeRealisation
import Definitions.Def_RH_HodgeRealisation
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.HodgeRealisation

section
open RH.Thesis

/-- **A Hodge realisation gives Mathlib's `RiemannHypothesis`**: `U x g` is orthogonal to `H x`, so the Hodge hypothesis gives
`B (U g) (U g) <= 0`, so `weilForm x g = -B (U g) (U g) >= 0` on every photon-orthogonal window: the sealed photon-free positivity. -/
@[blueprint "thm:rh-hodgerealisation-rh-of-hodgerealisation"]
theorem rh_of_hodgeRealisation (R : HodgeRealisation) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_HodgeRealisation_rh_of_hodgeRealisation.solution

end

end RH.HodgeRealisation
