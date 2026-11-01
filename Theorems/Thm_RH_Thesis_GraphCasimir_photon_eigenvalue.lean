-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/GraphCasimir.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.GraphCasimir.photon_eigenvalue
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean; laid out at the pin as module Plans.Nov01.GraphCasimir = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GraphCasimir_photon_eigenvalue
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Thesis.GraphCasimir

noncomputable section
open Complex
open scoped Real

/-- **The photon.** At `s = 0` (equivalently `s = 1`) the Ihara eigenvalue is `q + 1`. -/
@[blueprint "thm:thesis-graphcasimir-photon-eigenvalue"]
theorem photon_eigenvalue {q : ℝ} (hq : 0 < q) : iharaEig q 0 = q + 1 := by p2m_exact_reverting @P2MW.S_RH_Thesis_GraphCasimir_photon_eigenvalue.solution

end

end RH.Thesis.GraphCasimir
