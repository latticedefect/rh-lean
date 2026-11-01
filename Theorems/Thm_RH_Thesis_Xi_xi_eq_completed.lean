-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Xi.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xi_eq_completed
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Xi.lean; laid out at the pin as module Plans.Nov01.Xi = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xi_eq_completed
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.Xi

section
open Complex

/-- Away from the poles of Λ, ξ is `s(s−1)/2·Λ(s)`. -/
@[blueprint "thm:thesis-xi-xi-eq-completed"]
theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xi_eq_completed.solution

end

end RH.Thesis.Xi
