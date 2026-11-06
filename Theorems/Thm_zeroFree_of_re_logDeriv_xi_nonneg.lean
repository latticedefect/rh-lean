-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: zeroFree_of_re_logDeriv_xi_nonneg
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_zeroFree_of_re_logDeriv_xi_nonneg
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- `zeroFree_of_re_logDeriv_xi_nonneg` states that if `0 ≤ (logDeriv xi s).re` at every non-zero `s` with `θ < s.re`, then every zero `u` has `u.val.re ≤ θ`. -/
@[blueprint "thm:zerofree-of-re-logderiv-xi-nonneg"]
theorem zeroFree_of_re_logDeriv_xi_nonneg {θ : ℝ}
    (h : ∀ s : ℂ, θ < s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re) (u : XiZeros) : u.val.re ≤ θ := by p2m_exact_reverting @P2MW.S_zeroFree_of_re_logDeriv_xi_nonneg.solution

end
