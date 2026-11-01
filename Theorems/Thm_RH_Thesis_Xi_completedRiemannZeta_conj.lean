-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/XiConj.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.completedRiemannZeta_conj
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean; laid out at the pin as module Plans.Nov01.XiConj = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_completedRiemannZeta_conj
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.Xi

section
open Complex MeasureTheory Set

/-- **Λ conjugates too**, unconditionally on all `s` (the pole-correction terms
`1/s`, `1/(1-s)` conjugate by field-hom algebra alone — Lean's junk convention `1/0 = 0`
makes this hold even at the "poles" `s = 0, 1`, so there is no case split). -/
@[blueprint "thm:thesis-xi-completedriemannzeta-conj"]
theorem completedRiemannZeta_conj (s : ℂ) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_completedRiemannZeta_conj.solution

end

end RH.Thesis.Xi
