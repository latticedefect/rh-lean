-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/GraphCasimir.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.GraphCasimir.rh_iff_casimir_ge_quarter
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean; laid out at the pin as module Plans.Nov01.GraphCasimir = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GraphCasimir_rh_iff_casimir_ge_quarter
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

/-- **RH as the `¼` floor.** Equivalently: every nontrivial zero's Casimir is a real number `≥ ¼` —
the same positivity as the archimedean Casimir's, and the same floor the graph Casimir has at every
finite place. -/
@[blueprint "thm:thesis-graphcasimir-rh-iff-casimir-ge-quarter"]
theorem rh_iff_casimir_ge_quarter :
    RH.Thesis.RiemannHypothesis ↔
      ∀ s : ℂ, RH.Thesis.IsNontrivialZero s →
        (casimir s).im = 0 ∧ (1 / 4 : ℝ) ≤ (casimir s).re := by p2m_exact_reverting @P2MW.S_RH_Thesis_GraphCasimir_rh_iff_casimir_ge_quarter.solution

end

end RH.Thesis.GraphCasimir
