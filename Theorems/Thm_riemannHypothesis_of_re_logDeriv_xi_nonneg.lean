-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: riemannHypothesis_of_re_logDeriv_xi_nonneg
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_riemannHypothesis_of_re_logDeriv_xi_nonneg
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- If Re xi'/xi is nonnegative at every non-zero of xi with Re s > 1/2, then the Riemann Hypothesis holds. Proof path: RH.riemann_hypothesis_of_zeta_ne_zero — [Lagarias, <=] Re xi'/xi >= 0 on Re s>1/2 (xi s != 0) => RH; closes through the sealed door RH.riemann_hypothesis_of_zeta_ne_zero -/
@[blueprint "thm:riemannhypothesis-of-re-logderiv-xi-nonneg"]
theorem riemannHypothesis_of_re_logDeriv_xi_nonneg
    (h : ∀ s : ℂ, 1 / 2 < s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_riemannHypothesis_of_re_logDeriv_xi_nonneg.solution

end
