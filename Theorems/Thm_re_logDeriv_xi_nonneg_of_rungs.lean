-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: re_logDeriv_xi_nonneg_of_rungs
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_re_logDeriv_xi_nonneg_of_rungs
import Definitions.Def_RH_LineCount_Wire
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
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- If all rungs in (D, 4] are definite, then Re xi'/xi is nonnegative at non-zeros with Re s at least D/4. -/
@[blueprint "thm:re-logderiv-xi-nonneg-of-rungs"]
theorem re_logDeriv_xi_nonneg_of_rungs {D : ℝ} (hD : ∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D')
    {s : ℂ} (hs : D / 4 ≤ s.re) (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re := by p2m_exact_reverting @P2MW.S_re_logDeriv_xi_nonneg_of_rungs.solution

end
