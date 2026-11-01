-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/XiConj.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xi_conj
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean; laid out at the pin as module Plans.Nov01.XiConj = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xi_conj
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Xi

section
open Complex MeasureTheory Set

/-- **ξ is conjugate-symmetric — the mirror-band brick, promoted to ξ.** Direct from
`xi`'s own definition (`s(s−1)/2 · Λ₀(s) + ½`, `Xi.xi` line 38) and
`completedRiemannZeta₀_conj`: every factor is either a ring-hom-transparent polynomial in
`s` or `completedRiemannZeta₀ s`, and `½` is real. No case split on `s = 0, 1` is needed
(unlike `xi_eq_completed`) because `completedRiemannZeta₀_conj` already holds
everywhere. -/
@[blueprint "thm:thesis-xi-xi-conj"]
theorem xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xi_conj.solution

end

end RH.Thesis.Xi
