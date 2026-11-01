-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/XiConj.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.riemannZeta_conj
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean; laid out at the pin as module Plans.Nov01.XiConj = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_riemannZeta_conj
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

/-- **`riemannZeta` is conjugate-symmetric — the mirror-band brick.** ζ(conj s) =
conj(ζ(s)) for EVERY `s : ℂ`. Two cases: `s ≠ 0` reduces to `completedRiemannZeta_conj`
and `Gammaℝ_conj` via `riemannZeta_def_of_ne_zero`; `s = 0` is `riemannZeta_zero = -1/2`,
a real value fixed by `conj`, matching `conj 0 = 0`. -/
@[blueprint "thm:thesis-xi-riemannzeta-conj"]
theorem riemannZeta_conj (s : ℂ) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_riemannZeta_conj.solution

end

end RH.Thesis.Xi
