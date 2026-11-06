-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: rungDefinite_of_zeroFree
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_rungDefinite_of_zeroFree
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- If all zeros of xi have real part at most theta, then `RungDefinite D` holds for every D in (2, 4] with 4*theta < D. -/
@[blueprint "thm:rungdefinite-of-zerofree"]
theorem rungDefinite_of_zeroFree {θ : ℝ} (hθ : ∀ u : XiZeros, u.val.re ≤ θ) {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4)
    (hD : 4 * θ < D) : RungDefinite D := by p2m_exact_reverting @P2MW.S_rungDefinite_of_zeroFree.solution

end
