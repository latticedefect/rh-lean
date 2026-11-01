-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/GraphCasimir.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.GraphCasimir.casimir_im_eq_zero_iff
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean; laid out at the pin as module Plans.Nov01.GraphCasimir = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GraphCasimir_casimir_im_eq_zero_iff
import Definitions.Def_RH_Thesis_GraphCasimir
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.GraphCasimir

noncomputable section
open Complex
open scoped Real

/-- **A nontrivial zero's Casimir is real iff the zero is on the critical line.** -/
@[blueprint "thm:thesis-graphcasimir-casimir-im-eq-zero-iff"]
theorem casimir_im_eq_zero_iff {s : ℂ} (hs : RH.Thesis.IsNontrivialZero s) :
    (casimir s).im = 0 ↔ s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_GraphCasimir_casimir_im_eq_zero_iff.solution

end

end RH.Thesis.GraphCasimir
