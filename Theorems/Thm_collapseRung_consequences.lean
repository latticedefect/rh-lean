-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: collapseRung_consequences
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_collapseRung_consequences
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

/-- For D at least 2, if all zeros have real part at most 1 - 1/D, then Re xi'/xi is nonnegative for Re s at least 1 - 1/D and rungs in (4 - 4/D, 4] are definite. -/
@[blueprint "thm:collapserung-consequences"]
theorem collapseRung_consequences {D : ℝ} (hD : 2 ≤ D) (h : CollapseRung D) :
    (∀ s : ℂ, 1 - 1 / D ≤ s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re) ∧
    (∀ D' : ℝ, 4 - 4 / D < D' → D' ≤ 4 → RungDefinite D') := by p2m_exact_reverting @P2MW.S_collapseRung_consequences.solution

end
