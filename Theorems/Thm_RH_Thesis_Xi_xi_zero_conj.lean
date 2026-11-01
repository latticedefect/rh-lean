-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/XiConj.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xi_zero_conj
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean; laid out at the pin as module Plans.Nov01.XiConj = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xi_zero_conj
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

/-- **Every zero of ξ has a conjugate zero** — the mirror-band's raison d'être: if `ρ` is
a nontrivial zero, so is `conj ρ`. One line from `xi_conj`. -/
@[blueprint "thm:thesis-xi-xi-zero-conj"]
theorem xi_zero_conj {ρ : ℂ} (h : xi ρ = 0) : xi (starRingEnd ℂ ρ) = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xi_zero_conj.solution

end

end RH.Thesis.Xi
